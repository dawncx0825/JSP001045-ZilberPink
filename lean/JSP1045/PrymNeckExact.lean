import JSP1045.PrymNeckChord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Endpoint evaluation for a central chart with a single-valued
regular primitive. The endpoints may include a node. -/
noncomputable section
namespace JSP1045.Prym.Neck
open Set Filter Topology Metric
open scoped Interval
local notation "D" => ℂ × ℂ

theorem exact_line {r : ℝ} {a b t : ℂ} {F w : D → ℂ}
    (hw : ContinuousOn w (ball 0 r))
    (h : ∀ z ∈ ball (0:D) r, HasDerivAt (F ∘ horizontalFlow z) (w z) 0)
    (ha : ‖a‖ < r) (hb : ‖b‖ < r) (ht : ‖t‖ < r) :
    lineValue w a b t = F (chord a b t 1) - F (chord a b t 0) := by
  have u (x : ℝ) (hx : x ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (F ∘ chord a b t) (w (chord a b t x) * (b-a)) x := by
    rw [uIcc_of_le zero_le_one] at hx
    exact primitive_line (h _ (chord_in ha hb ht hx))
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt u (line_integrable hw ha hb ht)

end JSP1045.Prym.Neck
#print axioms JSP1045.Prym.Neck.exact_line
