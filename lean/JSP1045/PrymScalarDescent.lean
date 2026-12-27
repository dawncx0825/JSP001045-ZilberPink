import JSP1045.PrymAnalysisDescent
import JSP1045.PrymFilConclude

/-! It suffices to supply the finite system of scalar comparisons. -/
namespace JSP1045
open OAI.AlgebraicGeometry.ZilberPink
open Prym.NodeOrbit
attribute [local instance] Tangent.Edge.current Prym.NodeOrbit.geometry

theorem semi_of_scalar_comparisons (live : Availability.Live)
    {N : ℕ} (high : 2 < N) (plan : ScalarPlan N) : SemiabelianTarget :=
  semi_of_axis_comparisons live high (ScalarPlan.analysis (N := N) plan)

end JSP1045
#print axioms JSP1045.semi_of_scalar_comparisons
