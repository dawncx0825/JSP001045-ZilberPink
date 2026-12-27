import JSP1045.PrymNearGraph
import OAI.NumberTheory.Transcendence.Geo.An.Smooth

/-! Continuously extend the germ of a section of the parameter chart. -/
noncomputable section
namespace JSP1045.Prym.Near
open Set Function Filter Topology
open OAI.NumberTheory.Transcendence Analytic

private lemma shrink {U : Set ℂ} (h : U ∈ 𝓝 0) :
    ∃ f : C(ℂ,ℂ), (∀ z, f z ∈ U) ∧ ∀ᶠ z in 𝓝 0, f z = z := by
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp h
  let a := r/2
  have ha : 0 < a := half_pos hr
  have pos (z : ℂ) : 0 < max a ‖z‖ := ha.trans_le (le_max_left ..)
  refine ⟨⟨fun z => (a / max a ‖z‖) • z,
    (continuous_const.div (continuous_const.max continuous_norm)
      (fun z => (pos z).ne')).smul continuous_id⟩,?_,?_⟩
  · intro z
    apply hu
    rw [Metric.mem_ball,dist_zero_right]
    change ‖(a / max a ‖z‖) • z‖ < r
    rw [norm_smul,Real.norm_of_nonneg (div_pos ha (pos z)).le]
    have hh : a < r := half_lt_self hr
    exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_left (le_max_right a ‖z‖)
      (div_pos ha (pos z)).le).trans_eq (div_mul_cancel₀ a (pos z).ne')) hh
  · filter_upwards [Metric.ball_mem_nhds (0 : ℂ) ha] with z hz
    rw [Metric.mem_ball,dist_zero_right] at hz
    change (a / max a ‖z‖) • z = z
    rw [max_eq_left hz.le,div_self ha.ne',one_smul]

variable {B : Type} [TopologicalSpace B] [Plots B] {t : B → ℂ} {b : B}
theorem time_inverse (hi : HolIsoAt t b) (hz : t b = 0) :
    ∃ j : C(ℂ,B), j 0 = b ∧ (∀ᶠ y in 𝓝 b, j (t y) = y) ∧ ∀ᶠ z in 𝓝 0, t (j z) = z := by
  obtain ⟨e,hb,eq⟩ := hi.exists_chart
  have h0 : (0 : ℂ) ∈ e.target := by rw [← hz,← eq]; exact e.map_source hb
  obtain ⟨f,hf,h⟩ := shrink (e.open_target.mem_nhds h0)
  have c : Continuous (e.symm ∘ f) :=
    e.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous f.continuous hf
  refine ⟨⟨_,c⟩,?_,?_,?_⟩
  · change e.symm (f 0) = b
    rw [h.self_of_nhds,← hz,← eq,e.left_inv hb]
  · have a := hi.holAt.continuousAt.tendsto
    rw [hz] at a
    filter_upwards [a.eventually h,e.open_source.mem_nhds hb] with y hy he
    change e.symm (f (t y)) = y
    rw [hy,← eq,e.left_inv he]
  · filter_upwards [h] with z hz
    change t (e.symm (f z)) = z
    rw [← eq,e.right_inv (hf z),hz]

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.time_inverse
