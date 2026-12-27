import JSP1045.PinkGrowthFamily

/-! Finite dimensionality of the entire space of moderate sections, using
the thick charts and half-plane rays. The constants in the polynomial
growth bounds may depend on the section. -/

noncomputable section
namespace JSP1045.PinkGrowth

open OAI.AlgebraicGeometry.ZilberPink Pink PurePeriod AG
open OAI.NumberTheory.Transcendence Analytic Set Metric
open JSP1045.PinkBridge

variable {s : PureDomain} {L : FlagLine s} {Γ : Subgroup s.G}
  {A : Type} {d : ℕ} {size : s.G → ℝ} {τ B ρ : ℝ}

namespace Charts
variable (c : Charts L Γ A d size τ B ρ)

def localForm (f : L.formSpace Γ) (a : A) (v : Fin d → ℂ) : ℂ :=
  f.val (c.chart a v) (c.key a)

lemma analytic_local (f : L.formSpace Γ) (a : A) :
    AnalyticOnNhd ℂ (c.localForm f a) (closedBall 0 2) :=
  fun _ hv => ((((L.form f).hol _).comp (c.hol a _ (by simpa using hv))).apply _).analyticAt

lemma local_eq (f : L.formSpace Γ) (a : A) (v : Fin d → ℂ) (g : s.G)
    (h : g • s.o = c.chart a v) :
    c.localForm f a v = spark L g (c.key a) * reading L f.val g := by
  rw [localForm,← h,← reading_act (L.form f) g]
  exact mul_comm _ _

theorem bound (hb : 1 ≤ B) (pos : ∀ g, 0 < size g)
    (rays : ∀ g, size g < τ → Nonempty (Ray L size B g))
    (f : L.formSpace Γ) {M : ℝ} (hm : 0 ≤ M)
    (h : ∀ a v, ‖v‖ ≤ 1 → ‖c.localForm f a v‖ ≤ M) (g : s.G) :
    ‖reading L f.val g‖ ≤ B^(depth τ (pos g)+1) * M := by
  have bp : 0 ≤ B := zero_le_one.trans hb
  induction g using WellFounded.induction (measure (fun g => depth τ (pos g))).wf with
  | h g ih =>
    rcases le_or_gt τ (size g) with t|t
    · obtain ⟨a,v,k,hv,hk,e,b⟩ := c.thick g t
      have i := h a v hv
      rw [c.local_eq f a v _ e,norm_mul,reading_eqvt (L.form f) _ hk] at i
      refine le_trans ?_ (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hb (show 1 ≤ depth τ (pos g)+1 by omega)) hm)
      rw [pow_one]
      calc
        _ ≤ B * ‖spark L (k*g) (c.key a)‖ * ‖reading L f.val g‖ :=
          le_mul_of_one_le_left (norm_nonneg _) b
        _ ≤ B * M := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left i bp
    obtain ⟨r⟩ := rays g t
    rw [← r.start (L.form f)]
    apply (r.slow_value (L.form f)).max
    intro u
    have a := depth_lt τ (pos g) (pos _) t (r.gain u)
    rw [r.value_eq (L.form f),norm_mul]
    refine (mul_le_mul (r.boundary u) (ih _ a) (norm_nonneg _) bp).trans ?_
    rw [← mul_assoc,pow_succ B (depth τ (pos g)),mul_comm _ B]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb a) bp) hm

variable [Fintype A] [Nonempty A]

theorem detection (hb : 1 ≤ B) (hr : 0 < ρ) (pos : ∀ g, 0 < size g)
    (rays : ∀ g, size g < τ → Nonempty (Ray L size B g))
    (f : L.formSpace Γ) (ne : f ≠ 0) :
    ∃ a v, ‖v‖ ≤ 1 ∧ 0 < ‖c.localForm f a v‖ ∧
      ∀ z : ℂ, ‖z‖ = 2 → ‖c.localForm f a (z • v)‖ ≤
        (B * B^(depth τ hr + 1)) * ‖c.localForm f a v‖ := by
  obtain ⟨a,v,hv,mx⟩ := chart_maximum (c.analytic_local f)
  have h := c.bound hb pos rays f (norm_nonneg _) mx
  refine ⟨a,v,hv,?_,fun z hz => ?_⟩
  · by_contra! h0
    apply ne
    apply Subtype.ext
    funext x
    obtain ⟨g,_,rfl⟩ := s.trans s.o x
    have z := h g
    rw [le_antisymm h0 (norm_nonneg _),mul_zero,norm_le_zero_iff] at z
    exact (reading_act (L.form f) g).symm.trans (by rw [z,zero_smul]; rfl)
  · have hv' : ‖z • v‖ ≤ 2 := by
      rw [norm_smul,hz]; exact mul_le_of_le_one_right (by norm_num) hv
    obtain ⟨g,hg,e,b⟩ := c.large a _ hv'
    have bp : 0 ≤ B := zero_le_one.trans hb
    rw [c.local_eq f a _ g e,norm_mul,mul_assoc]
    refine mul_le_mul b ((h g).trans ?_) (norm_nonneg _) bp
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hb (Nat.succ_le_succ (depth_le τ _ _ hg))) (norm_nonneg _)

include c in
theorem finite (hb : 1 ≤ B) (hr : 0 < ρ) (pos : ∀ g, 0 < size g)
    (rays : ∀ g, size g < τ → Nonempty (Ray L size B g)) :
    FiniteDimensional ℂ (L.formSpace Γ) := by
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (2 * (B * B^(depth τ hr + 1)))
    (show (1 : ℝ) < 2 by norm_num)
  let n := Fintype.card A * N ^ d + 1
  have bound : Module.rank ℂ (L.formSpace Γ) < n := by
    by_contra! le
    obtain ⟨f,li⟩ := exists_linearIndependent_of_le_rank le
    obtain ⟨u,⟨j,hj⟩,miss⟩ := dependence (fun i => c.localForm (f i))
      (fun i => c.analytic_local (f i)) (N := N) (by simp [n]) hN
    have ne : ∑ i, u i • f i ≠ 0 := fun e => hj (Fintype.linearIndependent_iff.mp li u e j)
    apply miss
    simpa only [Detected,localForm,Submodule.coe_sum,Submodule.coe_smul_of_tower,
      Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using c.detection hb hr pos rays _ ne
  exact Module.finite_of_rank_eq_nat
    (Cardinal.cast_toNat_of_lt_aleph0 (bound.trans Cardinal.natCast_lt_aleph0)).symm

end Charts
end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.Charts.finite
