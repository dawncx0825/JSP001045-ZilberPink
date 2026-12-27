module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.Generation
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.Pairing
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.FormalDetector
import all OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.Criterion

/-! Keep the concrete predicate in the stable-realization argument.
The private lemma is used only in the proof, not in exported statements. -/
public section
namespace JSP1045.Prym
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration FlagRealization Availability

variable [Tangent.Current]

theorem realize : Criterion RealizableData :=
  criterion_of OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.lifts

theorem stable_builds (cert : ArcCertification) :
    DegreeEstimates.Stable RealizableData ∧ Builds RealizableData :=
  ⟨stable,builds cert⟩

end JSP1045.Prym
#print axioms JSP1045.Prym.realize
#print axioms JSP1045.Prym.stable_builds
