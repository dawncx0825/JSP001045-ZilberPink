import JSP1045.PrymNeckInvariant

/-! The holomorphic flow of the logarithmic vector contracts a local
one-form to a scalar. Radial and angular arcs are real slices. -/
noncomputable section
set_option maxHeartbeats 280000
namespace JSP1045.Prym.Neck
open Set Filter Topology
local notation "B" => ℂ × ℂ

def flow (z : B) (t : ℂ) := (Complex.exp t * z.1,Complex.exp (-t) * z.2)

lemma flow_zero (z : B) : flow z 0 = z := by simp [flow]

lemma flow_level (z : B) (t : ℂ) : (flow z t).1 * (flow z t).2 = z.1 * z.2 := by
  simp only [flow,Complex.exp_neg]
  rw [mul_mul_mul_comm,mul_inv_cancel₀ (Complex.exp_ne_zero _),one_mul]

lemma flow_deriv (z : B) : HasDerivAt (flow z) (logVector z) 0 := by
  have l := (Complex.hasDerivAt_exp 0).mul_const z.1
  have r := ((hasDerivAt_id' (0 : ℂ)).neg.cexp).mul_const z.2
  unfold flow logVector
  simpa using l.prodMk r

lemma flow_analytic (z : B) : AnalyticAt ℂ (flow z) 0 :=
  (analyticAt_id.cexp.mul analyticAt_const).prod
    (analyticAt_id.neg.cexp.mul analyticAt_const)

lemma flow_eval {z : B} {s : B → ℂ} (h : AnalyticAt ℂ s z) :
    deriv (s ∘ flow z) 0 = fderiv ℂ s z (logVector z) := by
  have a : HasFDerivAt s (fderiv ℂ s z) (flow z 0) := by
    rw [flow_zero]
    exact h.differentiableAt.hasFDerivAt
  exact (a.comp_hasDerivAt 0 (flow_deriv _)).deriv

lemma vertical_continuous {r s : B → ℂ} {z : B} (hr : AnalyticAt ℂ r z)
    (hs : AnalyticAt ℂ s z) :
    ContinuousAt (fun w => r w * deriv (s ∘ flow w) 0) z := by
  have c : ContinuousAt (fun w => fderiv ℂ s w (logVector w)) z :=
    hs.fderiv.continuousAt.clm_apply (by unfold logVector; fun_prop)
  refine (hr.continuousAt.mul c).congr ?_
  filter_upwards [hs.eventually_analyticAt] with w hw
  exact congrArg (r w * ·) (flow_eval hw).symm

end JSP1045.Prym.Neck
#print axioms JSP1045.Prym.Neck.vertical_continuous
