/-
SPDX-License-Identifier: Apache-2.0
Extends Control.bounded in OpenAI/math, commit
25d68c071b4859f800ddbe07a3d51f37830104d2,
OAI/NumberTheory/Transcendence/MixedTate/Jets/ThetaGaussian.lean,
to theta functions evaluated on arbitrary fixed real homology vectors.
-/
import OAI.NumberTheory.Transcendence.MixedTate.Jets.ThetaSystem

noncomputable section
namespace JSP1045.Jacobi
open Matrix OAI.NumberTheory.Transcendence.Exponential.Siegel ThetaSpace
open scoped Matrix.Norms.Elementwise
variable {g : ℕ} {τ : Mat g} {K : ℝ}

lemma real_bound (h : Control K τ) (a b : Fin g → ℝ) :
    ‖θ (Complex.ofReal ∘ a) (Complex.ofReal ∘ b) τ 0‖ ≤ K^g * ∑' n, cost a n := by
  rw [← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm (h.siegel.summable ..).norm).trans ?_
  refine ((h.siegel.summable ..).norm.tsum_le_tsum (fun n => ?_) ((summable_cost _).mul_left _))
  have z : Complex.im ∘ (Complex.ofReal ∘ b) = 0 := by ext; simp
  unfold θterm
  rw [zero_add, show (fun i => (n i : ℂ)) + (Complex.ofReal ∘ a) =
      Complex.ofReal ∘ (iv ℝ n + a) by ext; simp [iv], norm_θexp_real, z,
      dotProduct_zero,mul_zero,add_zero,neg_mul]
  apply bound_exp h.le
  refine (h.bound _).trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans h.le))
  exact le_mul_of_one_le_left (qvY_nonneg h.siegel _) (by linarith [Real.two_le_pi])

def expense (u : TChar g) (v : Idx g → ℝ) :=
  ∑' n, cost (xchar u + fstV v) n

lemma expense_nonneg (u : TChar g) (v : Idx g → ℝ) : 0 ≤ expense u v :=
  tsum_nonneg (cost_nonneg _)

theorem real_theta_bound (h : Control K τ) (u : TChar g) (v : Idx g → ℝ) :
    ‖thetaF u.vec τ (Complex.ofReal ∘ v)‖ ≤ K^g * expense u v := by
  let w := Complex.ofReal ∘ v
  let d := expi (fstV w ⬝ᵥ (sndV w + sndV u.vec + sndV u.vec))
  have hd : d ≠ 0 := Complex.exp_ne_zero _
  have hn : ‖d‖ = 1 := by
    simp [d,expi,Complex.norm_exp,w,fstV,sndV,TChar.vec,dotProduct]
  have t := thetaF_shift h.siegel.1 u.vec w 0
  rw [zero_dotProduct,zero_add,show expi 0 = 1 by simp [expi],mul_one] at t
  have t' : ‖thetaF (u.vec + w) τ 0‖ = ‖thetaF u.vec τ w‖ := by
    rw [t,norm_mul,hn,one_mul]
  let b := fun i => (u.2 i : ℝ) + sndV v i
  have ex : fstV (u.vec + w) = Complex.ofReal ∘ (xchar u + fstV v) := by
    ext; simp [fstV,w,TChar.vec,xchar]
  have ey : sndV (u.vec + w) = Complex.ofReal ∘ b := by
    ext; simp [sndV,w,TChar.vec,b]
  rw [← t',thetaF,ex,ey,mulVec_zero,thetaQuad,mulVec_zero,dotProduct_zero,
    show expi 0 = 1 by simp [expi],one_mul]
  exact real_bound h _ _

end JSP1045.Jacobi
#print axioms JSP1045.Jacobi.real_theta_bound
