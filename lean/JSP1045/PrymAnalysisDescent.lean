import JSP1045.PrymStrongApply
import JSP1045.PrymDescent
import OAI.AlgebraicGeometry.ZilberPink.Tangent.Transport

/-! The marked-curve argument gives finiteness for every complex
semiabelian variety once the grid estimates and the comparisons on
the chosen axes are available. The two structural instances are fixed. -/
namespace JSP1045
open OAI.AlgebraicGeometry.ZilberPink
open Prym.NodeOrbit
attribute [local instance] Tangent.Edge.current Prym.NodeOrbit.geometry

theorem semi_of_axis_comparisons (live : Availability.Live)
    {N : ℕ} (high : 2 < N) (plan : AnalysisPlan N) : SemiabelianTarget :=
  HallTile.semi_from_generated live (AnalysisPlan.generated (N := N) plan high)

end JSP1045
#print axioms JSP1045.semi_of_axis_comparisons
