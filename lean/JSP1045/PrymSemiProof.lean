import JSP1045.PrymDivMetric
import JSP1045.PrymDivScalar
import JSP1045.PrymScalarDescent
import JSP1045.MarkRealization
import OAI.NumberTheory.Transcendence.Geo.Log.DivisorProof

/-! Fix three as the lower bound parameter for the smoothing construction.
The sole remaining input is the arithmetic grid theorem. -/
namespace JSP1045
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink
open Prym.NodeOrbit
attribute [local instance] Tangent.Edge.current Prym.NodeOrbit.geometry
  BettiFrame.inputMixed BettiFrame.inputExtraction BettiFrame.inputLog
  LogSch.DivisorFacts.assemblyStep

theorem comparison_rule : Prym.Graph.FlagRule := by
  intro J k Y l V A _ σ W _ b N z v m flags h
  exact Prym.Graph.Measured.flag m flags h

theorem semi_of_live (live : Availability.Live) : SemiabelianTarget :=
  semi_of_scalar_comparisons live (N := 3) (by decide) (scalar_plan comparison_rule 3)

end JSP1045
#print axioms JSP1045.semi_of_live
