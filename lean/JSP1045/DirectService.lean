import OAI.AlgebraicGeometry.ZilberPink.Availability.GenerationCriterion
import JSP1045.DirectFamily
import OAI.AlgebraicGeometry.ZilberPink.Availability.GenerationImplication
import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.JetRank
import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.GroupBound
import OAI.AlgebraicGeometry.ZilberPink.Grid.Band.Existence

/-! Direct specialization of the OpenAI estimate inputs (BoundInputs)
at one system. Stability under products is unnecessary here. -/
noncomputable section
namespace JSP1045
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink
open Period DegreeEstimates Nonstandard Groups PeriodBounds MarkedSystems

theorem finish_system [Tangent.Current] (service : Availability.GenerationImpliesAvailability)
    (jet : JetRankEstimate) (mt : MumfordTateBound)
    {i : FI} {X : AffineSystem i} (g : X.Good) (t : X.HasTate)
    (w : MumfordTate.WeightCondition X) {R : DegreeEstimates.Predicate} (build : Availability.Builds R) (fit : Native R X) :
    Native Finished X := by
  unfold Availability.Builds at build
  unfold Native at fit ⊢
  eventually M =>
  let Y : InternalSystem := ☆(SystemData.mk i X)
  have good : ☆(Y.X.Good) := by transfer +zeta; exact g
  have tate : ☆(Y.X.HasTate) := by transfer +zeta; exact t
  have run : ☆(MumfordTate.WeightCondition Y.X) := by transfer +zeta; exact w
  have small : LimitedSize Y := ‡(limitedSize_fixed ⟨i,X⟩ g)
  have := ‡Grid.BandRules.event
  have := ‡AutWorld.event
  have av := ‡service Y good small (‡build Y good small (‡fit))
  exact ⟨‡jet Y good small av, ‡mt Y good tate run small av⟩

end JSP1045
