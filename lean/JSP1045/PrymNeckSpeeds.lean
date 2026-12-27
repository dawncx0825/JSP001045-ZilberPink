import JSP1045.PrymNeckFlow
import JSP1045.PrymNeckCircle
import Mathlib.Analysis.Complex.RealDeriv

/-! Derivatives of the two arcs in logarithmic coordinates. -/
noncomputable section
set_option maxHeartbeats 220000
namespace JSP1045.Prym.Neck

lemma radial_speed (ε x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (pt ε) ((x:ℂ)⁻¹ • logVector (pt ε x)) x := by
  have h := (hasDerivAt_id' x).ofReal_comp
  have k := ((hasDerivAt_const x (ε^2)).div (hasDerivAt_id' x) hx).ofReal_comp
  convert h.prodMk k using 1
  · rfl
  apply Prod.ext
  · simp [pt,logVector,hx]
  · simp only [logVector,pt,Prod.smul_snd,smul_eq_mul]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hx]
    <;> ring

lemma radial_time (ε x : ℝ) (hx : x ≠ 0) : (pt ε x).1 * (pt ε x).2 = (ε:ℂ)^2 := by
  simp [pt]; field_simp [Complex.ofReal_ne_zero.mpr hx]

lemma circle_speed (ε θ : ℝ) :
    HasDerivAt (mid ε) (Complex.I • logVector (mid ε θ)) θ := by
  have k := (hasDerivAt_id' θ).ofReal_comp
  have l := ((k.mul_const Complex.I).cexp).const_mul (ε:ℂ)
  have r := ((k.neg.mul_const Complex.I).cexp).const_mul (ε:ℂ)
  simp only [mid,circleMap_zero,Complex.ofReal_neg,logVector,Prod.smul_mk,smul_eq_mul]
  convert l.prodMk r using 1
  all_goals simp [funext_iff,mid,circleMap_zero] <;> constructor <;> ring

end JSP1045.Prym.Neck
#print axioms JSP1045.Prym.Neck.radial_speed
#print axioms JSP1045.Prym.Neck.circle_speed
