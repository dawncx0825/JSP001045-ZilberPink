import JSP1045.PrymPanel
import JSP1045.PrymModel
import JSP1045.PrymBaseChange
import JSP1045.PrymCompact

/-! The two pieces of the Legendre period input supplied by the logarithmic bundle. -/
noncomputable section
namespace JSP1045.Prym

open OAI.NumberTheory.Transcendence
open AlgebraicGeometry CategoryTheory Module Cell Geo Function Groups Matrix
open PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems MumfordTate IteratedPeriods

variable [Mixed] [LogFam.EvalFacts] [FrameMixed] [BettiMarkingLaws]
  

theorem familyRules : FamilyRules where
  test h i := period_test h i
  bc a h i := base_change a h i
  panel D _ _ m d := compact_panel D m d

end JSP1045.Prym
#print axioms JSP1045.Prym.familyRules
