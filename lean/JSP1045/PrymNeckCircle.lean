import JSP1045.PrymNeckHalf
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap

/-! Integrate the logarithmic form u dx/x on an angular arc through
the middle of xy = ε². This also covers the full vanishing circle. -/
noncomputable section
set_option maxHeartbeats 260000
namespace JSP1045.Prym.Neck
open Set Filter Topology MeasureTheory Metric
variable {R C : ℝ} {u : ℂ × ℂ → ℂ}

def mid (ε θ : ℝ) : ℂ × ℂ := (circleMap 0 ε θ, circleMap 0 ε (-θ))

lemma mid_norm (ε θ : ℝ) : ‖mid ε θ‖ = |ε| := by
  simp only [mid,Prod.norm_def,norm_circleMap_zero,max_self]

lemma mid_time (ε θ : ℝ) : (mid ε θ).1 * (mid ε θ).2 = (ε:ℂ)^2 := by
  simp only [mid,circleMap_zero,Complex.ofReal_neg,neg_mul,Complex.exp_neg]
  rw [mul_mul_mul_comm,mul_inv_cancel₀ (Complex.exp_ne_zero _),mul_one,sq]

def angular (u : ℂ × ℂ → ℂ) (a b ε : ℝ) := ∫ θ in a..b, u (mid ε θ) * Complex.I

theorem circle (r : 0 < R) (c : ContinuousOn u (closedBall 0 R))
    (h : ∀ z ∈ closedBall (0 : ℂ × ℂ) R, ‖u z - u 0‖ ≤ C * ‖z‖) (a b : ℝ) :
    Tendsto (angular u a b) (𝓝[>] (0 : ℝ)) (𝓝 ((b-a) • (u 0 * Complex.I))) := by
  rw [← tendsto_sub_nhds_zero_iff,tendsto_zero_iff_norm_tendsto_zero]
  have lim : Tendsto (fun ε : ℝ => C * ε * |b-a|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (((show Tendsto (fun x : ℝ => x) (𝓝[>] (0 : ℝ)) (𝓝 0) from
      tendsto_id.mono_right nhdsWithin_le_nhds).const_mul C).mul_const |b-a|)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ lim
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds r).filter_mono nhdsWithin_le_nhds]
    with ε he er
  have e : |ε| = ε := abs_of_pos he
  have m (θ) : mid ε θ ∈ closedBall 0 R := by
    rw [mem_closedBall_zero_iff,mid_norm,e];exact er.le
  have co : Continuous (mid ε) := by unfold mid circleMap; fun_prop
  have ic : IntervalIntegrable (fun θ => u (mid ε θ) * Complex.I) volume a b :=
    ((c.comp co.continuousOn (fun x _ => m x)).mul continuousOn_const).intervalIntegrable
  change ‖angular u a b ε - _‖ ≤ _
  rw [angular,← intervalIntegral.integral_const,← intervalIntegral.integral_sub ic intervalIntegrable_const]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro θ _
  rw [← sub_mul,norm_mul,Complex.norm_I,mul_one]
  simpa only [mid_norm,e] using h _ (m θ)

end JSP1045.Prym.Neck
#print axioms JSP1045.Prym.Neck.circle
