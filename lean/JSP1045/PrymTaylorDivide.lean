import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring

/-! One Taylor coefficient is enough for specializing a meromorphic
algebraic connection, including cancellation of apparent poles. -/
noncomputable section
namespace JSP1045.Prym.Disk
open Filter _root_.Topology

lemma quotient_step {f : ℂ → ℂ} {a : ℂ} {k : ℕ}
    (h : AnalyticAt ℂ f 0)
    (l : Tendsto (fun z => f z / z^(k+1)) (𝓝[≠] 0) (𝓝 a)) :
    Tendsto (fun z => deriv f z / z^k) (𝓝[≠] 0) (𝓝 ((k+1:ℂ)*a)) := by
  let g := Function.update (fun z => f z / z^(k+1)) 0 a
  have e : g =ᶠ[𝓝[≠] 0] (fun z => f z / z^(k+1)) :=
    by filter_upwards [self_mem_nhdsWithin] with u hu using Function.update_of_ne (show u ≠ 0 from hu) _ _
  have c : ContinuousAt g 0 := by
    rw [← continuousWithinAt_compl_self,ContinuousWithinAt,show g 0 = a from Function.update_self ..]
    exact l.congr' e.symm
  have an : AnalyticAt ℂ g 0 := by
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ c
    filter_upwards [self_mem_nhdsWithin,h.eventually_analyticAt.filter_mono nhdsWithin_le_nhds]
      with z hz ha
    have n : z ≠ 0 := hz
    apply (ha.differentiableAt.div (differentiableAt_id.pow (k+1)) (pow_ne_zero _ n)).congr_of_eventuallyEq
    filter_upwards [isOpen_compl_singleton.mem_nhds n] with u hu
    exact Function.update_of_ne (show u ≠ 0 from hu) _ _
  have v : Tendsto (fun z => deriv g z * z + g z * (k+1:ℂ)) (𝓝[≠] 0) (𝓝 ((k+1:ℂ)*a)) := by
    have p : ContinuousAt (fun z => deriv g z * z + g z * (k+1:ℂ)) 0 := (an.deriv.continuousAt.mul continuousAt_id).add (c.mul (continuousAt_const (y := (k+1:ℂ))))
    have b := p.tendsto
    simp only [mul_zero,zero_add,show g 0 = a from Function.update_self ..] at b
    rw [mul_comm (k+1:ℂ) a]
    exact b.mono_left nhdsWithin_le_nhds
  apply v.congr'
  filter_upwards [self_mem_nhdsWithin,an.eventually_analyticAt.filter_mono nhdsWithin_le_nhds]
    with z hz ha
  have n : z ≠ 0 := hz
  have eq : f =ᶠ[𝓝 z] fun u => g u * u^(k+1) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds n] with u hu
    exact (div_mul_cancel₀ (f u) (pow_ne_zero (k+1) (show u ≠ 0 from hu))).symm.trans
      (by simp only [g,Function.update_of_ne (show u ≠ 0 from hu)])
  have t := (ha.differentiableAt.hasDerivAt.mul (hasDerivAt_pow (k+1) z)).deriv
  rw [eq.deriv_eq,← Pi.mul_def,t,
    Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ,eq_div_iff (pow_ne_zero k n)]
  ring

end JSP1045.Prym.Disk
#print axioms JSP1045.Prym.Disk.quotient_step
