import Mathlib.Analysis.Complex.Schwarz

/-! A polynomial Harnack bound on the closed right half-plane with one
unit of room to its left. -/
noncomputable section
namespace JSP1045.Jacobi
open Complex Metric Set
open scoped ComplexConjugate

private def disk (w : ℂ) := (1 + 3*w)/(1-w)
private def upper (a w : ℂ) := (w-a)/(w-conj a)

private lemma disk_mem {w : ℂ} (h : ‖w‖ < 1) : -1 < (disk w).re := by
  have n : w ≠ 1 := by rintro rfl; simp at h
  have p : 0 < normSq (1-w) := normSq_pos.mpr (sub_ne_zero.mpr n.symm)
  rw [disk,div_re,← add_div,lt_div_iff₀ p]
  have k : normSq w < 1 := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
  simp [normSq_apply] at k ⊢
  nlinarith

private lemma upper_ne {a w : ℂ} (ha : 0 < a.im) (hw : 0 < w.im) : w - conj a ≠ 0 := by
  intro h
  have t := congrArg Complex.im h
  simp at t
  linarith

private lemma upper_eq (a w : ℂ) :
    ‖w-conj a‖^2 - ‖w-a‖^2 = 4 * w.im * a.im := by
  simp [← normSq_eq_norm_sq,normSq_apply]; ring

private lemma upper_mem {a w : ℂ} (ha : 0 < a.im) (hw : 0 < w.im) :
    ‖upper a w‖ ≤ 1 := by
  rw [upper,norm_div,div_le_iff₀ (norm_pos_iff.mpr (upper_ne ha hw)),one_mul]
  nlinarith [upper_eq a w,mul_pos hw ha,norm_nonneg (w-conj a),norm_nonneg (w-a)]

private lemma frac_diff (z : ℂ) : ‖z+3‖^2 - ‖z-1‖^2 = 8*(1+z.re) := by
  simp [← normSq_eq_norm_sq,normSq_apply]; ring

theorem harnack {f : ℂ → ℂ} (hf : ∀ z : ℂ, -1 < z.re → DifferentiableAt ℂ f z)
    (pos : ∀ z : ℂ, -1 < z.re → 0 < (f z).im)
    {z : ℂ} (hz : 0 ≤ z.re) :
    (f 1).im ≤ ‖z+3‖^2 * (f z).im := by
  have ha := pos 1 (by norm_num)
  have hw := pos z (by linarith)
  have n : z + 3 ≠ 0 := by
    intro h; have e := congrArg Complex.re h; simp at e; linarith
  let t := (z-1)/(z+3)
  have ht : ‖t‖ < 1 := by
    unfold t; rw [norm_div,div_lt_iff₀ (norm_pos_iff.mpr n),one_mul]
    nlinarith [frac_diff z,norm_nonneg (z-1),norm_nonneg (z+3)]
  let r := fun w => upper (f 1) (f (disk w))
  have d : DifferentiableOn ℂ r (ball 0 1) := by
    intro w h
    have l := mem_ball_zero_iff.mp h
    have ne : 1 - w ≠ 0 := sub_ne_zero.mpr (by intro e; rw [← e,norm_one] at l; exact lt_irrefl _ l)
    have c : DifferentiableAt ℂ disk w := by unfold disk; fun_prop (disch := assumption)
    have b := (hf _ (disk_mem l)).comp w c
    exact ((b.sub_const _).div (b.sub_const _) (upper_ne ha (pos _ (disk_mem l)))).differentiableWithinAt
  have u := Complex.norm_le_norm_of_mapsTo_ball d
    (fun w h => mem_closedBall_zero_iff.mpr (upper_mem ha (pos _ (disk_mem (mem_ball_zero_iff.mp h)))))
    (by simp [r,upper,disk]) ht
  have et : disk t = z := by
    have ne : 1 - t ≠ 0 := sub_ne_zero.mpr (by intro e; rw [← e,norm_one] at ht; exact lt_irrefl _ ht)
    rw [disk,div_eq_iff ne]
    unfold t; field_simp; ring
  change ‖upper (f 1) (f (disk t))‖ ≤ ‖(z-1)/(z+3)‖ at u
  rw [et,upper,norm_div,norm_div,div_le_div_iff₀ (norm_pos_iff.mpr (upper_ne ha hw))
    (norm_pos_iff.mpr n)] at u
  have l := pow_le_pow_left₀ (by positivity) u 2
  rw [mul_pow,mul_pow] at l
  have le : 8 * ‖f z - conj (f 1)‖^2 ≤ 4 * (f z).im * (f 1).im * ‖z+3‖^2 := by
    nlinarith only [l,mul_le_mul_of_nonneg_right (show 8 ≤ ‖z+3‖^2-‖z-1‖^2 by
      rw [frac_diff]; linarith) (sq_nonneg ‖f z-conj (f 1)‖),
      congrArg (· * ‖z+3‖^2) (upper_eq (f 1) (f z))]
  have lb : (f 1).im ^ 2 ≤ ‖f z - conj (f 1)‖^2 := by
    rw [← normSq_eq_norm_sq,normSq_apply,sub_im,conj_im]
    nlinarith [sq_nonneg (f z - conj (f 1)).re]
  apply (mul_le_mul_iff_left₀ ha).mp
  nlinarith
end JSP1045.Jacobi
#print axioms JSP1045.Jacobi.harnack
