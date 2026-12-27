import JSP1045.SliceArithmetic
import JSP1045.MarkFrobWeights

/-! The weight condition is unconditional on every chart.
The degree bound for mixed Shimura varieties is independent. -/
namespace JSP1045.HallTile
open OAI.AlgebraicGeometry.ZilberPink
attribute [local instance] Tangent.Edge.current

theorem weight_test : WeightTest := fun _ Q => FrobWeight.geometric Q

theorem semi_from_curve_boundary (live : Availability.Live)
    (growth : GrowthTest) (boundary : CurveBoundaryTest) : SemiabelianTarget :=
  semi_from_curves live growth weight_test boundary

end JSP1045.HallTile
#print axioms JSP1045.HallTile.weight_test
#print axioms JSP1045.HallTile.semi_from_curve_boundary
