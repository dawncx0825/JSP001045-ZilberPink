import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import JSP1045.PinkGrowthGain
import JSP1045.PinkGrowthDirection

/-! Elementary bounds for the adjoint flow in a variable Euclidean metric. -/
noncomputable section
namespace JSP1045.PinkGrowth
open scoped InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma ode_scale {f : ℝ → V} {a : ℝ} (h : ∀ t, HasDerivAt f (a • f t) t) (t : ℝ) :
    f t = Real.exp (a * t) • f 0 := by
  let g (s : ℝ) := Real.exp (-a * s) • f s
  have z (s : ℝ) : HasDerivAt g 0 s := by
    have b : HasDerivAt (fun s : ℝ => Real.exp (-a * s)) (Real.exp (-a * s) * (-a)) s := by
      simpa using (((hasDerivAt_id' s).const_mul (-a)).exp)
    simpa [g,smul_smul] using! b.smul (h s)
  have e : g t = g 0 := is_const_of_deriv_eq_zero
    (fun s => (z s).differentiableAt) (fun s => (z s).deriv) t 0
  simpa [g,smul_smul,← Real.exp_add] using congrArg (Real.exp (a*t) • ·) e

lemma ode_lower {f g : ℝ → V} {C : ℝ}
    (h : ∀ t, HasDerivAt f (g t) t) (b : ∀ t, ‖g t‖ ≤ C * ‖f t‖)
    {t : ℝ} (ht : 0 ≤ t) : ‖f 0‖ ≤ Real.exp (C * t) * ‖f t‖ := by
  let W (s : ℝ) := (Real.exp (C*s))^2 * ‖f s‖^2
  have d (s : ℝ) : HasDerivAt W
      ((Real.exp (C*s))^2 * (2 * (C * ‖f s‖^2 + ⟪f s,g s⟫_ℝ))) s := by
    have a : HasDerivAt (fun s : ℝ => Real.exp (C*s)) (Real.exp (C*s)*C) s := by
      simpa using (((hasDerivAt_id' s).const_mul C).exp)
    convert (a.pow 2).mul (h s).norm_sq using 1
    simp only [Pi.pow_apply]; ring
  have m : Monotone W := by
    refine monotone_of_deriv_nonneg (fun s => (d s).differentiableAt) fun s => ?_
    rw [(d s).deriv]
    apply mul_nonneg (sq_nonneg _)
    have l := (abs_le.mp (abs_real_inner_le_norm (f s) (g s))).1
    apply mul_nonneg (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left (b s) (norm_nonneg (f s))]
  have r : ‖f 0‖^2 ≤ (Real.exp (C*t) * ‖f t‖)^2 := by simpa [W,mul_pow] using m ht
  exact le_of_sq_le_sq r (by positivity)

variable {E : Type} [LieRing E] [LieAlgebra ℝ E]

structure Flow (J : E ≃ₗ[ℝ] V) where
  run : E → ℝ → E ≃ₗ⁅ℝ⁆ E
  start : ∀ h w, run h 0 w = w
  fixed : ∀ h t, run h t h = h
  diff : ∀ h w t, HasDerivAt (fun s => J (run h s w)) (J ⁅h,run h t w⁆) t

namespace Flow
variable {J : E ≃ₗ[ℝ] V} (U : Flow J)

lemma scale {h w : E} {a : ℝ} (e : ⁅h,w⁆ = a • w) (t : ℝ) :
    U.run h t w = Real.exp (a*t) • w := by
  have f (s : ℝ) : HasDerivAt (fun r => J (U.run h r w)) (a • J (U.run h s w)) s := by
    have d := U.diff h w s
    have eq : ⁅h,U.run h s w⁆ = a • U.run h s w := by
      simpa only [LieEquiv.map_lie,U.fixed,map_smul] using congrArg (U.run h s) e
    rwa [eq,map_smul] at d
  apply J.injective
  simpa [U.start] using ode_scale f t

lemma stationary {h w : E} (e : ⁅h,w⁆ = 0) (t : ℝ) : U.run h t w = w := by
  simpa using U.scale (h := h) (w := w) (a := 0) (by simp [e]) t

lemma lower {C t : ℝ} (ht : 0 ≤ t) (h w : E)
    (b : ∀ v : E, ‖J ⁅h,v⁆‖ ≤ C * ‖J v‖) :
    ‖J w‖ ≤ Real.exp (C*t) * ‖J (U.run h t w)‖ := by
  simpa [U.start] using ode_lower (U.diff h w) (fun s => b _) ht

end Flow
end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.Flow.scale
#print axioms JSP1045.PinkGrowth.Flow.lower
