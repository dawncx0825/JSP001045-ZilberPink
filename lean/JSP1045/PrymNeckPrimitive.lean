import JSP1045.PrymNeckProfile

/-! Pull back a local primitive defined only on the level curve.
No holomorphic extension through the ambient bidisk is needed. -/
noncomputable section
set_option maxHeartbeats 260000
namespace JSP1045.Prym.Neck
open Filter Topology
local notation "D" => ℂ × ℂ

lemma flow_pt {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (ε : ℝ) :
    flow (pt ε x) (↑(Real.log y - Real.log x) : ℂ) = pt ε y := by
  have h : Complex.exp (↑(Real.log y - Real.log x) : ℂ) = (↑(y/x) : ℂ) := by
    rw [← Complex.ofReal_exp,Real.exp_sub,Real.exp_log hy,Real.exp_log hx]
  simp only [flow,pt,Complex.exp_neg,h,← Complex.ofReal_inv,← Complex.ofReal_mul]
  apply Prod.ext <;> simp only <;> exact congrArg Complex.ofReal (by field_simp)

lemma flow_mid (ε θ φ : ℝ) :
    flow (mid ε θ) (↑(φ - θ) * Complex.I) = mid ε φ := by
  simp only [flow,mid,circleMap_zero,Complex.ofReal_sub,Complex.ofReal_neg]
  apply Prod.ext
  · simp only [mul_left_comm (Complex.exp _),← Complex.exp_add]
    ring_nf
  · simp only [mul_left_comm (Complex.exp _),← Complex.exp_add]
    ring_nf

variable {f : D → ℂ} {v : ℂ}

lemma primitive_radial {ε x : ℝ} (hx : 0 < x)
    (h : HasDerivAt (f ∘ flow (pt ε x)) v 0) :
    HasDerivAt (f ∘ pt ε) (v / x) x := by
  let a := fun y : ℝ => (↑(Real.log y - Real.log x) : ℂ)
  have ha : HasDerivAt a (↑(x⁻¹)) x :=
    ((Real.hasDerivAt_log hx.ne').sub_const (Real.log x)).ofReal_comp
  have h' : HasDerivAt (f ∘ flow (pt ε x)) v (a x) := by simpa [a] using h
  rw [div_eq_mul_inv,← Complex.ofReal_inv]
  apply (h'.comp x ha).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx] with y hy
  exact congrArg f (flow_pt hx hy ε).symm

lemma primitive_circle {ε θ : ℝ}
    (h : HasDerivAt (f ∘ flow (mid ε θ)) v 0) :
    HasDerivAt (f ∘ mid ε) (v * Complex.I) θ := by
  let a := fun y : ℝ => (↑(y-θ):ℂ) * Complex.I
  have ha : HasDerivAt a Complex.I θ := by
    simpa only [Complex.ofReal_one,one_mul] using
      (((hasDerivAt_id' θ).sub_const θ).ofReal_comp.mul_const Complex.I)
  have h' : HasDerivAt (f ∘ flow (mid ε θ)) v (a θ) := by simpa [a] using h
  apply (h'.comp θ ha).congr_of_eventuallyEq
  exact .of_forall fun y => congrArg f (flow_mid ε θ y).symm

end JSP1045.Prym.Neck
#print axioms JSP1045.Prym.Neck.primitive_radial
#print axioms JSP1045.Prym.Neck.primitive_circle
