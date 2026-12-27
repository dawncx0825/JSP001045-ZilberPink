import JSP1045.PrymNeckTrace

/-! Central path identities for a radial arc and a vanishing circle. -/
noncomputable section
namespace JSP1045.Prym.Neck
open Set Metric
open scoped unitInterval
local notation "D" => ℂ × ℂ

lemma reparam_axis {r : ℝ} (hr : 0 ≤ r) {P : D → Prop}
    (h : ∀ x ∈ Icc 0 r, P ((x:ℂ),0)) :
    ∀ x ∈ Icc (0:ℝ) 1, P (chord 0 r 0 x) := by
  intro x hx
  have m : x*r ∈ Icc 0 r := ⟨mul_nonneg hx.1 hr,
    (mul_le_mul_of_nonneg_right hx.2 hr).trans (one_mul _).le⟩
  simpa [chord] using h _ m

lemma radial_central (r : ℝ) (i : I) :
    Neck.pt 0 (Path.segment 0 r i) = chord 0 r 0 i := by
  simp [Neck.pt,chord,Path.segment_apply,AffineMap.lineMap_apply_module,smul_eq_mul]

lemma regular_zero {a b : ℂ} (i : I) :
    chord a b ((↑(0:ℝ):ℂ)^2) i = chord a b 0 i := by simp

lemma center_vanish {R : ℝ} {y s n α k : D → ℂ}
    (h : CentralDisk y s n α R) (hr : 0 < R)
    (nk : k 0 ≠ 0) (root : ∀ z ∈ ball (0:D) R, z.1-z.2 = k z * y z) :
    n 0 = 0 := by
  have hz : (0:D) ∈ ball 0 R := mem_ball_self hr
  have hy : y 0 = 0 := (mul_eq_zero.mp (show k 0 * y 0 = 0 by
    rw [← root _ hz];simp)).resolve_left nk
  obtain ⟨sq,e⟩ := h.rel _ hz rfl
  have hs : s 0 = 0 := by
    rw [hy,zero_pow (by decide : 2 ≠ 0)] at sq
    exact eq_zero_of_pow_eq_zero sq.symm
  rw [e,hs,zero_mul]

end JSP1045.Prym.Neck
#print axioms JSP1045.Prym.Neck.center_vanish
