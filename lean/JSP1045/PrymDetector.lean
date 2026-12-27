module
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Construction
public import OAI.AlgebraicGeometry.ZilberPink.Tangent.Transport
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.FirstPeriods
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.CleanExistence
import JSP1045.ArithMovingCusp

/-! Curve detection by middle convolution from the square-parameter
Legendre coefficient and the upstream clean coefficient construction. -/
public section
namespace JSP1045.Prym
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration

attribute [local instance] Tangent.Edge.current HodgeMetric.Direct.rules LineCohomology.rules

theorem detector (c : Coefficients.LegendreExistence) : CurveDetection.CurveCriterion :=
  CurveDetection.curveCriterion Coefficients.exists_clean c

end JSP1045.Prym
#print axioms JSP1045.Prym.detector
