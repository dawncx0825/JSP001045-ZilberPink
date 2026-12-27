import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! A radial half of xy = ε². The moving inner boundary is ε.
The sup norm of (x, ε²/x) on this half is exactly x. -/
noncomputable section
set_option maxHeartbeats 280000
namespace JSP1045.Prym.Neck
open Set Filter Topology MeasureTheory Metric
variable {R : ℝ} {u : ℂ × ℂ → ℂ}

def pt (ε x : ℝ) : ℂ × ℂ := (x,↑(ε^2 / x : ℝ))
def radial (u : ℂ × ℂ → ℂ) (ε x : ℝ) : ℂ := u (pt ε x) / x

lemma radius {ε x : ℝ} (h : 0 ≤ ε) (hx : ε < x) : ‖pt ε x‖ = x := by
  have p := h.trans_lt hx
  rw [pt,Prod.norm_def,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos p,abs_of_nonneg (by positivity : 0 ≤ ε ^ 2 / x)]
  exact max_eq_left ((div_le_iff₀ p).mpr (by nlinarith))

lemma radial_cont (c : ContinuousOn u (closedBall 0 R)) {ε : ℝ} (h : 0 ≤ ε) :
    ContinuousOn (radial u ε) (Ioc ε R) := by
  have ne : ∀ x ∈ Ioc ε R, (x : ℂ) ≠ 0 :=
    fun _ hx => Complex.ofReal_ne_zero.mpr (h.trans_lt hx.1).ne'
  have d : ContinuousOn (pt ε) (Ioc ε R) := by
    apply Complex.continuous_ofReal.continuousOn.prodMk
    exact Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.div continuousOn_id (fun _ hx => (h.trans_lt hx.1).ne'))
  exact (c.comp d fun x hx => by rw [mem_closedBall_zero_iff,radius h hx.1];exact hx.2).div
    Complex.continuous_ofReal.continuousOn ne

theorem half (r : 0 < R) (c : ContinuousOn u (closedBall 0 R)) {C : ℝ} (pos : 0 ≤ C)
    (b : ∀ z ∈ closedBall (0 : ℂ × ℂ) R, ‖u z‖ ≤ C * ‖z‖) :
    Tendsto (fun ε => ∫ x in ε..R, radial u ε x) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x in 0..R, radial u 0 x)) := by
  let F (ε : ℝ) := (Ioc ε R).indicator (radial u ε)
  have win : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < R :=
    Eventually.and self_mem_nhdsWithin (by exact (eventually_lt_nhds r).filter_mono nhdsWithin_le_nhds)
  rw [intervalIntegral.integral_of_le r.le]
  have t : Tendsto (fun ε => ∫ x in Ioc 0 R, F ε x) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x in Ioc 0 R, radial u 0 x)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    · filter_upwards [win] with ε he
      unfold F
      rw [
        aestronglyMeasurable_indicator_iff measurableSet_Ioc,
        Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_left he.1.le)]
      exact (radial_cont c he.1.le).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [win] with ε he
      filter_upwards with x
      by_cases hx : x ∈ Ioc ε R
      · rw [show F ε x = _ from indicator_of_mem hx _,radial,norm_div,Complex.norm_real,
          Real.norm_eq_abs,abs_of_pos (he.1.trans hx.1)]
        apply (div_le_iff₀ (he.1.trans hx.1)).mpr
        have k := b (pt ε x) (by rw [mem_closedBall_zero_iff,radius he.1.le hx.1]; exact hx.2)
        rwa [radius he.1.le hx.1] at k
      · simpa only [F,indicator_of_notMem hx,norm_zero] using pos
    · exact integrableOn_const (by simp)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have d : Tendsto (fun ε => pt ε x) (𝓝[>] (0 : ℝ)) (𝓝 (pt 0 x)) := by
      exact (show Continuous (fun ε => pt ε x) from by unfold pt; fun_prop).continuousWithinAt
    have p := c _ (show pt 0 x ∈ closedBall 0 R by
      rw [mem_closedBall_zero_iff,radius le_rfl hx.1];exact hx.2)
    have l := p.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨d,by
      filter_upwards [win,(eventually_lt_nhds hx.1).filter_mono nhdsWithin_le_nhds] with ε he ex
      rw [mem_closedBall_zero_iff,radius he.1.le ex]; exact hx.2⟩)
    apply (l.div_const (x : ℂ)).congr'
    filter_upwards [(eventually_lt_nhds hx.1).filter_mono nhdsWithin_le_nhds] with ε he
    exact (indicator_of_mem (show x ∈ Ioc ε R from ⟨he,hx.2⟩) (radial u ε)).symm
  apply t.congr'
  filter_upwards [win] with ε he
  unfold F
  rw [intervalIntegral.integral_of_le he.2.le,integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_left he.1.le)]

end JSP1045.Prym.Neck
#print axioms JSP1045.Prym.Neck.half
