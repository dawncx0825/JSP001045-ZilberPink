import JSP1045.PinkPureBoundary

/-! Decay of the Petersson readings of the peak sections. The length of
a representative within a factor two of the shortest one controls every
summand simultaneously. This gives compactness modulo the arithmetic
group without choosing a fundamental set. -/

noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink PurePeriod
open OAI.NumberTheory.Transcendence Analytic Filter Topology Set Matrix
open JSP1045.PinkGrowth
open scoped Matrix.Norms.Operator

variable {s : PureDomain} {L M : FlagLine s} {Γ : Subgroup s.G}

def Reduced (Γ : Subgroup s.G) (g : s.G) : Prop :=
  ∀ k : Γ, s.size g ≤ 2 * s.size (k.val * g)

theorem reduce_rep (Γ : Subgroup s.G) (g : s.G) : ∃ k : Γ, Reduced Γ (k.val * g) := by
  let f := fun k : Γ => s.size (k.val * g)
  have b : (2:ℝ) ≤ ⨅ k, f k := le_ciInf fun k => s.two_le_size _
  obtain ⟨k,hk⟩ := exists_lt_of_ciInf_lt
    (show (⨅ k, f k) < 2 * ⨅ k, f k by linarith)
  have bb : BddBelow (range f) := ⟨2,by rintro _ ⟨k,rfl⟩; exact s.two_le_size _⟩
  refine ⟨k,fun j => hk.le.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))⟩
  simpa only [f,Subgroup.coe_mul,mul_assoc] using ciInf_le bb (j*k)

/-- All positive superlevels have compact representatives. -/
def Decays (f : L.formSpace Γ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : Set s.D, IsCompact C ∧ ∀ g : s.G,
    ε ≤ ‖reading L f.val g‖ → ∃ k ∈ Γ, k • g • s.o ∈ C

theorem decays_of_reduced {f : L.formSpace Γ} {A : ℝ}
    (h : ∀ g, Reduced Γ g → s.size g * ‖reading L f.val g‖ ≤ A) : Decays f := by
  intro ε he
  refine ⟨_,(s.compact (A / ε)).image (s.cont s.o),fun g hg => ?_⟩
  obtain ⟨k,hk⟩ := reduce_rep Γ g
  have a := h _ hk
  rw [reading_eqvt (L.form f) _ k.property] at a
  have b : s.size (k.val*g) ≤ A / ε := (le_div_iff₀ he).mpr
    ((mul_le_mul_of_nonneg_left hg (s.size_nonneg _)).trans a)
  refine ⟨k.val,k.property,k.val*g,⟨(s.norm_le_size _).trans b,?_⟩,mul_smul ..⟩
  exact (s.norm_le_size _).trans ((s.size_inv _).le.trans b)

variable (p : Peak L) {h : s.G} (q : p.Major Γ h)

include q in
theorem peak_decay :
    ∀ᶠ d : ℕ in atTop, ∃ A : ℝ, ∀ g, Reduced Γ g →
      s.size g * ‖p.raw h d (fun _ : Γ => 1) g‖ ≤ A := by
  obtain ⟨C,t,c,z⟩ := p.growth
  let D := 2 * (s.size h * C)
  have dpos : 0 ≤ D := mul_nonneg (by norm_num) (mul_nonneg (s.size_nonneg _) c)
  filter_upwards [eventually_ge_atTop (q.m + t*(q.r+1))] with d hd
  refine ⟨(∑' k, q.u k) * D^(q.r+1),fun g hg => ?_⟩
  let a : Γ → ℂ := fun _ => 1
  rw [mul_comm]
  have b := ((q.hasSum (le_trans (Nat.le_add_right ..) hd) (Peak.small_one Γ) g).mul_right
    (s.size g : ℂ)).norm_le_of_bounded (q.sum.hasSum.mul_right (D^(q.r+1)))
  rw [← Real.norm_of_nonneg (s.size_nonneg g),← Complex.norm_real,← norm_mul]
  apply b
  · intro k
    let j := h⁻¹ * k.val * g
    let r := ‖p.eta j‖
    have rp : 1 ≤ r := p.le j
    have rp' : 0 < r := zero_lt_one.trans_le rp
    have key : s.size g ≤ D * r ^ t := by
      have e : h * j = k.val * g := by simp [j,← mul_assoc]
      refine (hg k).trans ?_
      rw [← e]; unfold D; rw [mul_assoc,mul_assoc]
      exact mul_le_mul_of_nonneg_left ((s.size_mul ..).trans
          (mul_le_mul_of_nonneg_left (z j) (s.size_nonneg _))) (by norm_num)
    have a0 := q.bound le_rfl (Peak.small_one Γ) g k
    have nda (n : ℕ) : ‖p.term h n a g k‖ = 1 / r^n := by
      rw [Peak.term,norm_div,norm_pow]; simp [a,r,j]
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (s.size_nonneg _),nda]
    rw [nda] at a0
    have low := (div_le_iff₀ (pow_pos rp' _)).mp a0
    have f := mul_le_mul_of_nonneg_right low (s.size_nonneg g)
    rw [one_mul] at f
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (pow_pos rp' _)]
    refine f.trans ?_
    rw [mul_right_comm _ (r^q.m),mul_assoc (q.u k),← pow_succ]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (s.size_nonneg _) key (q.r+1)) (q.un k)) (pow_nonneg rp'.le _)).trans ?_
    rw [mul_pow,← pow_mul,← mul_assoc (q.u k),mul_assoc _ (r^_),← pow_add,add_comm (t*(q.r+1))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ rp hd)
      (mul_nonneg (q.un k) (pow_nonneg dpos _))

lemma power_scalar {d : ℕ} (t : FlagLinePower L M d) :
    ∃ c : ℂ, ∀ g : s.G, t.f (spark L g) = c • spark M g := by
  obtain ⟨c,e⟩ := M.line_mul (spark_mem M 1) (spark_ne M 1)
    (t.line _ (spark_mem L 1))
  refine ⟨c,fun g => ?_⟩
  rw [spark_one,spark_one] at e
  change t.f (L.R (s.r g) *ᵥ L.baseGenerator) = _
  rw [t.eqv,← e,mulVec_smul]
  rfl

include p in
theorem peak_cusp [CManifold s.D] (w : SummableAction Γ) (x : s.D) :
    ∀ᶠ n : ℕ in atTop, ∃ f : (FlagLinePower.high L n).formSpace Γ, f.val x ≠ 0 ∧ Decays f := by
  obtain ⟨h,-,rfl⟩ := s.trans s.o x
  obtain ⟨q⟩ := p.major w h
  have l := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))
  filter_upwards [l.eventually (peak_decay p q),l.eventually (eventually_ge_atTop q.m),
    l.eventually ((p.flashes w (Peak.small_one Γ) h).eventually_ne one_ne_zero)] with n bd hn ne
  let t := FlagLinePower.tall L n
  obtain ⟨A,b⟩ := bd
  obtain ⟨c,ec⟩ := power_scalar t
  refine ⟨⟨_,q.scalar t hn⟩,?_,decays_of_reduced (A := A * ‖c‖) ?_⟩
  · dsimp only
    rw [q.reach_eq t hn (Peak.small_one Γ)]
    exact smul_ne_zero ne ((t.zero _).not.mpr (spark_ne _ _))
  intro g hg
  have e : (p.raw h (2^n) (fun _ : Γ => 1) g * c) • spark (FlagLinePower.high L n) g =
      p.reach t h (fun _ : Γ => 1) (g • s.o) := by
    rw [q.reach_eq t hn (Peak.small_one Γ),ec,smul_smul]
  dsimp only [reading]
  rw [ratio_eq (spark_ne _ _) e,norm_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (b _ hg) (norm_nonneg _)

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.peak_decay
#print axioms JSP1045.PinkBridge.peak_cusp
