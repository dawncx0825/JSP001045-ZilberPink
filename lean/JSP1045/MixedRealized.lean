import JSP1045.PrymLegendreProof
import JSP1045.PrymDetector
import JSP1045.PrymService
import JSP1045.ArithMovingCusp
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.Criterion
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.FirstPeriods
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.Generation

/-! The stable predicate for the mixed case is built from the same
certified arcs as the arithmetic service. Its geometric criterion uses
the explicit Legendre system. -/
namespace JSP1045.MixedProof
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration DegreeEstimates

attribute [local instance] Tangent.Edge.current HodgeMetric.Direct.rules LineCohomology.rules

theorem realized :
    ∃ R, Stable R ∧ Availability.Builds R ∧ CurveDetection.GenerationCriterion (Native R) := by
  have : CurveDetection.CurveCriterion := Prym.detector Prym.legendre_complete
  obtain ⟨R, stable, build, criterion⟩ := FlagRealization.exists_stable_realization Prym.certified
  exact ⟨R, stable, build, GeometricDetection.generationCriterion R criterion⟩

end JSP1045.MixedProof
#print axioms JSP1045.MixedProof.realized
