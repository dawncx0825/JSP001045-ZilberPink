import JSP1045.PinkGrowthRay

/-! A common holomorphic factor for the constant and exponential blocks
on vertical rays, with explicit cost at their imaginary boundary. -/
noncomputable section
namespace JSP1045.Jacobi
open JSP1045.PinkGrowth Complex

def damp (a : ℝ) (z : ℂ) := Complex.exp (-((|a| : ℝ) : ℂ) * (z-1))

lemma damp_one (a : ℝ) : damp a 1 = 1 := by simp [damp]

lemma damp_norm (a : ℝ) (t : ℝ) :
    ‖damp a (t * I)‖ = Real.exp |a| := by
  simp [damp,norm_exp]

lemma slow_exp {r : ℝ} (hr : r ≤ 0) :
    Slow (fun z : ℂ => Complex.exp ((r : ℂ) * (z-1))) := by
  refine ⟨fun z _ => by fun_prop,Real.exp (-r),(Real.exp_pos _).le,0,fun z hz => ?_⟩
  rw [pow_zero,mul_one,norm_exp,Real.exp_le_exp]
  simp
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hr hz]

lemma slow_damp (a : ℝ) : Slow (damp a) := by
  unfold damp; simpa only [ofReal_neg] using slow_exp (neg_nonpos.mpr (abs_nonneg a))

lemma slow_both (a : ℝ) :
    Slow (fun z => damp a z * Complex.exp ((a : ℂ) * (z-1))) := by
  have c := slow_exp (sub_nonpos.mpr (le_abs_self a))
  simpa only [damp,← Complex.exp_add,← add_mul,ofReal_sub,ofReal_add,ofReal_neg,sub_eq_neg_add] using c

end JSP1045.Jacobi
#print axioms JSP1045.Jacobi.slow_both
