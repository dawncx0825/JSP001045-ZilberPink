import JSP1045.PinkPureSeparate
import JSP1045.PinkPureLower
import JSP1045.PinkPureSlash

/-! Comparing a translated denominator against finite translates of sections.
The estimates concern the scalar readings in the same moving frame, which
cancels in the ratios. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink PurePeriod
open OAI.NumberTheory.Transcendence Analytic Filter Topology Set
open FormList FlagLinePower

variable {s : PureDomain} {L : FlagLine s} {Γ Δ : Subgroup s.G}
    {I X : Type} {x : s.D} {U : Set X} {n : ℕ}

theorem Control.dominate [Fintype I] {b : L.formSpace Γ} {F : I → L.formSpace Γ}
    {p : X → s.D} {r : X → ℝ} (pos : ∀ y ∈ U, 0 < r y)
    (compact : ∀ ε : ℝ, 0 < ε → ∃ C : Set s.D, IsCompact C ∧
      ∀ y ∈ U, ε ≤ r y → ∃ g ∈ Γ, g • p y ∈ C)
    {f : I → X → ℂ} {D A : ℝ} (d : 0 < D) (a : 0 < A)
    (low : ∀ y ∈ U, r y ^ n ≤ D * ∑ i, ‖f i y‖)
    (val : ∀ y ∈ U, ∃ (v : L.m → ℂ) (u : ℂ),
      v ≠ 0 ∧ (∀ i, f i y • v = (F i).val (p y)) ∧
      u • v = b.val (p y) ∧ ‖u‖ ≤ A * r y ^ (n+1)) :
    Control (p '' U) b := by
  refine ⟨I,inferInstance,F,fun M => ?_⟩
  let B := D * (Fintype.card I * |M| * A) + 1
  have bp : 0 < B := by unfold B; positivity
  obtain ⟨C,k,hc⟩ := compact B⁻¹ (by positivity)
  refine ⟨C,k,?_⟩
  rintro _ ⟨y,hy,rfl⟩ nz eq
  apply hc y hy
  have rp := pos y hy
  obtain ⟨v,u,nv,ff,bv,t⟩ := val y hy
  have est (i : I) : ‖f i y‖ ≤ |M| * (A * r y ^ (n+1)) := by
    have e : ratio ((F i).val (p y)) (b.val (p y)) * u = f i y := by
      apply smul_left_injective ℂ nv
      dsimp only
      rw [mul_smul,bv,ff,ratio_smul (L.form (F i)) (L.form b) nz]
    rw [← e,norm_mul]
    exact mul_le_mul ((eq i).trans (le_abs_self _)) t (norm_nonneg _) (abs_nonneg _)
  rw [inv_le_iff_one_le_mul₀ bp]
  apply le_of_mul_le_mul_right _ (pow_pos rp n)
  rw [one_mul]
  refine (low y hy).trans ((mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => est i) d.le).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,pow_succ]
  unfold B
  linarith only [mul_nonneg rp.le (pow_nonneg rp.le n)]

theorem Control.shift {b : L.formSpace Γ} {V : Set s.D} (c : Control V b)
    {g : s.G} (h : ∀ k ∈ Γ, g * k * g⁻¹ ∈ Γ)
    (l : ∀ k ∈ Γ, g⁻¹ * k * g ∈ Γ) :
    Control ((fun y => g • y) ⁻¹' V)
      (⟨slash L g b.val,slash_form (L.form b) h⟩ : L.formSpace Γ) := by
  obtain ⟨J,fj,z,p⟩ := c
  refine ⟨J,fj,(fun i => ⟨slash L g (z i).val,slash_form (L.form (z i)) h⟩),fun M => ?_⟩
  obtain ⟨C,k,w⟩ := p M
  refine ⟨_, k.image (f := fun x : s.D => g⁻¹ • x) (continuous_iff_continuousAt.mpr fun x => (s.hol g⁻¹ x).continuousAt),fun y hy n e => ?_⟩
  change slash L g b.val y ≠ 0 at n
  have m : b.val (g • y) ≠ 0 := fun u => n (by rw [slash,u,map_zero])
  obtain ⟨a,ha,d⟩ := w _ hy m (fun i => by
    have t : ratio (slash L g (z i).val y) (slash L g b.val y) =
        ratio ((z i).val (g • y)) (b.val (g • y)) := by
      apply ratio_eq n
      rw [slash,slash,← map_smul,ratio_smul (L.form _) (L.form _) m]
    rw [← t]
    exact e i)
  refine ⟨_,l a ha,_,d,?_⟩
  rw [mul_smul,mul_smul]

lemma slash_ne {g : s.G} {u : s.D → L.m → ℂ} (nz : u (g • x) ≠ 0) :
    slash L g u x ≠ 0 := by
  intro h
  have a := congrArg (travel L g) h
  rw [slash,← travel_mul,mul_inv_cancel,travel_one,map_zero] at a
  exact nz a

lemma Controlled.shift {V : Set s.D} {g : s.G} (c : Controlled L Γ (g • x) V)
    (h : ∀ k ∈ Γ, g * k * g⁻¹ ∈ Γ) (l : ∀ k ∈ Γ, g⁻¹ * k * g ∈ Γ) :
    Controlled L Γ x ((fun y => g • y) ⁻¹' V) := by
  obtain ⟨n,b,t,a⟩ := c
  exact ⟨n,_,t.shift h l,slash_ne (g := g) a⟩

theorem Control.sample [Fintype I] {Γ₀ : Subgroup s.G} {δ α : s.G}
    (free : SummableAction Γ₀) (le : Γ ≤ Γ₀) (ha : α ∈ Γ₀) (ex : α ∉ Γ)
    (sep : ∀ x y, (∀ g ∈ Γ, g • x ≠ y) → L.Sep Γ x y)
    {p : X → s.D} {r : X → ℝ} (pos : ∀ y ∈ U, 0 < r y)
    (compact : ∀ ε : ℝ, 0 < ε → ∃ C : Set s.D, IsCompact C ∧
      ∀ y ∈ U, ε ≤ r y → p y ∈ C)
    {f : I → X → ℂ} {D : ℝ} (d : 0 < D)
    (low : ∀ y ∈ U, r y ^ n ≤ D * ∑ i, ‖f i y‖)
    {g : I → s.G} {F : I → L.formSpace Γ} {v : X → L.m → ℂ}
    (nv : ∀ y ∈ U, v y ≠ 0)
    (num : ∀ y ∈ U, ∀ i, f i y • v y = slash L (g i) (F i).val (p y))
    (den : ∀ a : L.formSpace Γ, ∃ A : ℝ, 0 < A ∧
      ∀ y ∈ U, ∃ u : ℂ, u • v y =
        slash L δ a.val (p y) - slash L (α*δ) a.val (p y) ∧ ‖u‖ ≤ A * r y ^ (n+1))
    (st : ∀ i, ∀ k ∈ Δ, g i * k * (g i)⁻¹ ∈ Γ)
    (sd : ∀ k ∈ Δ, δ * k * δ⁻¹ ∈ Γ)
    (sa : ∀ k ∈ Δ, α * δ * k * (α * δ)⁻¹ ∈ Γ) (x : s.D) :
    ∃ b : L.formSpace Δ, Control (p '' U) b ∧ b.val x ≠ 0 := by
  obtain ⟨a,h,nz,e⟩ := sep (δ • x) (α • δ • x) (fun q hq t => ex (by
    have w := free.free _ (mul_mem (inv_mem ha) (le hq)) (δ • x)
      (by rw [mul_smul,t,inv_smul_smul])
    exact (inv_mul_eq_one.mp w).symm ▸ hq))
  let b : L.formSpace Δ := ⟨_,(slash_form h sd).sub (slash_form h sa)⟩
  refine ⟨b,?_,?_⟩
  · obtain ⟨A,ap,z⟩ := den ⟨a,h⟩
    refine Control.dominate (F := fun i => ⟨_,slash_form (L.form (F i)) (st i)⟩)
      pos ?_ d ap low ?_
    · intro ε hε
      obtain ⟨C,k,w⟩ := compact ε hε
      exact ⟨C,k,fun y hy u => ⟨1,one_mem _,by rw [one_smul]; exact w _ hy u⟩⟩
    · intro y hy
      obtain ⟨u,l,t⟩ := z _ hy
      exact ⟨v y,u,nv y hy,num y hy,l,t⟩
  · change slash L δ a x - slash L (α*δ) a x ≠ 0
    have z : slash L (α*δ) a x = 0 := by rw [slash,mul_smul,e,map_zero]
    rw [z,sub_zero]
    exact slash_ne nz

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.Control.dominate
#print axioms JSP1045.PinkBridge.Control.shift
#print axioms JSP1045.PinkBridge.Control.sample
