import JSP1045.PrymDetector
import JSP1045.PrymLegendreProof

namespace JSP1045.Prym
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration
attribute [local instance] Tangent.Edge.current

theorem curve_criterion : CurveDetection.CurveCriterion :=
  detector legendre_complete

end JSP1045.Prym
#print axioms JSP1045.Prym.curve_criterion
