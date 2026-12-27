import JSP1045.MarkRealization
import JSP1045.MarkArtin
import JSP1045.MarkedRoute
import JSP1045.PrymService

/-! Discharge resolution, singular and étale comparison, the mixed Hodge
structure, logarithmic evaluation and extraction for the marked route. -/
namespace JSP1045.HallTile

open BettiFrame

theorem semi_from_services (ar : Services) (models : Models) : SemiabelianTarget :=
  @semi_from_marked inputMixed inputLog MarkArtin.laws inputFrame inputResolution inputExtraction
    ar models

open OAI.AlgebraicGeometry.ZilberPink.Availability
attribute [local instance] OAI.AlgebraicGeometry.ZilberPink.Tangent.Edge.current

theorem semi_from_live (live : Live) (models : Models) : SemiabelianTarget :=
  semi_from_services ⟨Prym.certified,Prym.service live⟩ models

end JSP1045.HallTile
#print axioms JSP1045.HallTile.semi_from_live
