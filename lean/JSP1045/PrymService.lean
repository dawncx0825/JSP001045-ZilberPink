module

public import OAI.AlgebraicGeometry.ZilberPink.Tangent.Transport
import JSP1045.ArithMovingCusp
import JSP1045.ArithDeligne
public import OAI.AlgebraicGeometry.ZilberPink.Availability.AvailabilityImplication
public import OAI.AlgebraicGeometry.ZilberPink.Availability.CertifiedArcs

/-! Concrete arc certification. Only the grid transmission input remains
for the passage from a realizable system to the arithmetic estimates. -/
public section
namespace JSP1045.Prym
open OAI.NumberTheory.Transcendence.Groups
open OAI.AlgebraicGeometry.ZilberPink
open Availability

attribute [local instance] Tangent.Edge.current HodgeMetric.Direct.rules

theorem certified : ArcCertification :=
  certifyArcs HodgeMetric.Direct.settled

theorem service (h : Live) : GenerationImpliesAvailability :=
  availableOfGeneration certified h

end JSP1045.Prym
#print axioms JSP1045.Prym.certified
#print axioms JSP1045.Prym.service
