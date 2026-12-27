import JSP1045.PrymNeckGrowth
import JSP1045.PrymNeckResidue

/-! The full radial integral, including its logarithmic part,
has the growth required by nilpotent untwisting. -/
noncomputable section
set_option maxHeartbeats 280000
namespace JSP1045.Prym.Neck
open Filter Topology Metric
variable {R C : ℝ} {u : ℂ × ℂ → ℂ}

lemma log_ratio (r : 0 < R) : Slow (fun ε => (Real.log (R / ε) : ℂ)) := by
  have a : Slow (fun _ => (Real.log R : ℂ)) := Slow.of_limit tendsto_const_nhds
  apply (a.sub (Slow.log.mul_const (1/2))).congr
  filter_upwards [self_mem_nhdsWithin] with ε he
  rw [Real.log_div r.ne' (show 0 < ε from he).ne',Real.log_pow]
  push_cast
  ring

theorem slow_radial (r : 0 < R) (c : ContinuousOn u (closedBall 0 R)) (pos : 0 ≤ C)
    (b : ∀ z ∈ closedBall (0 : ℂ × ℂ) R, ‖u z - u 0‖ ≤ C * ‖z‖) :
    Slow (fun ε => value u ε R) := by
  apply ((Slow.of_limit (finite_part r c pos b)).add ((log_ratio r).mul_const (u 0))).congr
  filter_upwards with ε
  ring

theorem slow_cross (r : 0 < R) (c : ContinuousOn u (closedBall 0 R)) (pos : 0 ≤ C)
    (b : ∀ z ∈ closedBall (0 : ℂ × ℂ) R, ‖u z - u 0‖ ≤ C * ‖z‖) :
    Slow (fun ε => value u ε R + value (u ∘ Prod.swap) ε R) := by
  apply ((Slow.of_limit (cross r c pos b)).add ((log_ratio r).mul_const (2 * u 0))).congr
  filter_upwards with ε
  ring

end JSP1045.Prym.Neck
#print axioms JSP1045.Prym.Neck.slow_cross
