import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.PolynomialGrowth
import OAI.NumberTheory.Transcendence.Shared.Grid.Matrix
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Logarithmic and nilpotent factors of the half-plane lift have
polynomially bounded norm, as do their inverses. -/
noncomputable section
namespace JSP1045.PinkGrowth
open OAI.AlgebraicGeometry.ZilberPink.PurePeriod
open OAI.NumberTheory.Transcendence
open NormedSpace Filter

abbrev Half := {z : ℂ // 0 ≤ z.re}
def budget (z : Half) : ℝ := 2 + ‖z.val‖

lemma budget_lb (z : Half) : 2 ≤ budget z := le_add_of_nonneg_right (norm_nonneg _)

lemma budget_log (z : Half) :
    |Real.log ((1 + z.val.re)/2)| ≤ Real.log (budget z) := by
  have p := z.property
  have l : 0 < (1 + z.val.re)/2 := by linarith
  have a : 0 < budget z := lt_of_lt_of_le (by norm_num) (budget_lb z)
  rw [← Real.exp_le_exp,Real.exp_log a]
  rcases le_total 0 (Real.log ((1 + z.val.re)/2)) with h|h
  · rw [abs_of_nonneg h,Real.exp_log l,budget]
    linarith [Complex.re_le_norm z.val,norm_nonneg z.val]
  · rw [abs_of_nonpos h,Real.exp_neg,Real.exp_log l,← one_div]
    exact le_trans ((div_le_iff₀ l).mpr (by linarith) : (1 : ℝ) / ((1+z.val.re)/2) ≤ 2) (budget_lb z)

section
variable {T : Type} [NormedRing T] [NormOneClass T] [NormedAlgebra ℝ T] [CompleteSpace T]

lemma exp_estimate (x : T) : ‖exp x‖ ≤ Real.exp ‖x‖ := by
  rw [Real.exp_eq_exp_ℝ,exp_eq_tsum ℝ (𝔸 := T),exp_eq_tsum ℝ (𝔸 := ℝ)]
  refine (norm_tsum_le_tsum_norm (norm_expSeries_summable' (𝕂 := ℝ) x)).trans
    ((norm_expSeries_summable' (𝕂 := ℝ) x).tsum_le_tsum ?_ (expSeries_summable' (𝕂 := ℝ) ‖x‖))
  intro n
  rw [norm_smul,Real.norm_of_nonneg (by positivity),smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le x n) (by positivity)

lemma soft_log (X : T) :
    Soft ⊤ budget (fun z => exp (Real.log ((1 + z.val.re)/2) • X)) := by
  obtain ⟨n,hn⟩ := exists_nat_ge ‖X‖
  refine (Soft.top_iff budget_lb).mpr ⟨n,fun z => (exp_estimate _).trans ?_⟩
  have pos : 1 ≤ budget z := one_le_two.trans (budget_lb z)
  rw [norm_smul,Real.norm_eq_abs,← Real.exp_log (zero_lt_one.trans_le pos),← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  rw [mul_comm _ ‖X‖]
  exact mul_le_mul hn (budget_log z) (abs_nonneg _) (by positivity)

lemma soft_nil (X : T) (nil : IsNilpotent X) :
    Soft ⊤ budget (fun z => exp ((z.val.im/2) • X)) := by
  obtain ⟨n,hn⟩ := nil
  have h (z : Half) : ((z.val.im/2) • X)^n = 0 := by rw [smul_pow,hn,smul_zero]
  have b : Soft ⊤ budget (fun z => z.val.im/2) := by
    apply Soft.self.of_le
    refine .of_forall fun z => ?_
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2),budget]
    linarith [Complex.abs_im_le_norm z.val,norm_nonneg z.val]
  simp only [Grid.exp_of_pow_zero ℝ (h _)]
  exact Soft.sum fun i _ => (Soft.const _).smul ((b.smul (Soft.const X)).pow i)

end
end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.soft_log
#print axioms JSP1045.PinkGrowth.soft_nil
