import JSP1045.PrymDivTimeEdge
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Tangential.LogAnalysis
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Degeneration

/-! The logarithmic argument of every marked normal ray goes to high
imaginary part, uniformly over a bounded angular shift. -/
noncomputable section
namespace JSP1045.Prym.Cusp
open Matrix Filter _root_.Topology OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent Coefficients LegendreFamily
open FlagGeneration.CurveDetection
open scoped unitInterval
local notation "tail" => 𝓝[>] (0:I)
variable {H U : Hall} {e : Edge H.A U.A} {x : H.Pt}
    (d : MarkedRay U e x.toRingHom)

lemma gate (i : I) (hi : 0 < i) : d.ray.point i e.t ≠ 0 := by
  rw [d.loc i hi,RingHom.comp_apply]
  exact (e.loc_unit.map _).ne_zero

lemma high_argument : Tendsto d.ray.z tail high := by
  change Tendsto d.ray.z _ Jacobi.high
  rw [Jacobi.Stream.high_eq,tendsto_comap_iff]
  have l := (continuous_points.mp d.runs.cont e.t).tendsto 0
  simp only [d.runs.start,RingHom.comp_apply,e.zero,map_zero] at l
  exact (l.mono_left nhdsWithin_le_nhds).congr'
    (eventually_mem_nhdsWithin.mono fun i hi => (d.runs.exp i (gate d i hi)).symm)

lemma early : ∀ᶠ v in tail, ∀ j : I, ‖d.ray.point (v*j) e.t‖ < 1 := by
  have l := (continuous_points.mp d.runs.cont e.t).norm.tendsto 0
  simp only [d.runs.start,RingHom.comp_apply,e.zero,map_zero,norm_zero] at l
  obtain ⟨r,hr,h⟩ := (nhdsGT_basis_Ioc_of_exists_gt ⟨(1:I),zero_lt_one⟩).mem_iff.mp
    ((l.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds zero_lt_one))
  filter_upwards [Ioc_mem_nhdsGT hr] with v hv
  intro j
  rcases eq_or_lt_of_le (unitInterval.nonneg' (t := v*j)) with z|z
  · rw [← z,d.runs.start,RingHom.comp_apply,e.zero,map_zero,norm_zero]
    exact zero_lt_one
  exact h ⟨z,unitInterval.mul_le_left.trans hv.2⟩

lemma high_angle {p : ℂ → Prop} (k : ∀ᶠ z in high, p z) :
    ∀ᶠ z in high, ∀ j : I, p (z + (j:ℝ)) := by
  obtain ⟨r,_,h⟩ := high_basis.eventually_iff.mp k
  apply high_basis.eventually_iff.mpr
  refine ⟨r,trivial,fun z hz j => h ?_⟩
  change r < (z + (j:ℝ)).im
  change r < z.im at hz
  simpa only [Complex.add_im,Complex.ofReal_im,add_zero] using hz

end JSP1045.Prym.Cusp
#print axioms JSP1045.Prym.Cusp.high_argument
#print axioms JSP1045.Prym.Cusp.early
