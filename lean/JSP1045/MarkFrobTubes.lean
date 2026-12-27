import JSP1045.MarkFrobBase
import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes.Henselian
import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes.Rigidity
import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes.Neighborhoods
import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes.AffineVanishing

/-! Rigidity over the valuation ring and affine vanishing. -/
namespace JSP1045.FrobWeight
open OAI.NumberTheory.Transcendence PeriodRelations.FinitePlaces Tubes EtaleRealization

attribute [local instance] MarkArtin.kit smooth_generic coherent
  continuous integral_bc devissage
  Hen.assemblyStep_henFacts RigidityTorsion.assemblyStep
  Rigidity.assemblyStep Morse.assemblyStepBettiVanishing AffineVanishing.assemblyStep

theorem affine_vanishing : AffineVanishing := inferInstance

end JSP1045.FrobWeight
#print axioms JSP1045.FrobWeight.affine_vanishing
