import JSP1045.ParameterTags
import JSP1045.DirectService
import OAI.AlgebraicGeometry.ZilberPink.Tangent.Transport
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Estimates
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.OppositeReturns
import OAI.AlgebraicGeometry.ZilberPink.Jet.Main
import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.Estimates

/-! Discharge the return, tangent, jet-rank and group estimate inputs by
the corresponding OpenAI theorems, without the global degree bound. -/
noncomputable section
namespace JSP1045
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open OAI.AlgebraicGeometry.ZilberPink
open Period DegreeEstimates

attribute [local instance] Tangent.Edge.current

theorem finish_from_generation (service : Availability.GenerationImpliesAvailability)
    {i : FI} {X : AffineSystem i} (g : X.Good) (t : X.HasTate)
    (w : MumfordTate.WeightCondition X) {R : DegreeEstimates.Predicate}
    (build : Availability.Builds R) (fit : Native R X) :
    Native Finished X := by
  exact finish_system service Jet.task (MumfordTate.finish ReturnEstimates.opposite)
    g t w build fit

theorem semi_of_verified (s : LocalSystems) : SemiabelianTarget :=
  semi_of_local_systems ReturnEstimates.bridges s

end JSP1045
