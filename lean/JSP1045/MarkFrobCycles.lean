import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh.ScalarExtension
import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh.Positivity
import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh.FixedPoints
import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.LineQuotient
import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Splitting
import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Cutting
import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Intersection
import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Purity.EvenPencils
import OAI.NumberTheory.Transcendence.Deep.Weil.NodeResolve

/-! Algebraic-cycle and pencil geometry inputs to Frobenius purity. -/
namespace JSP1045.FrobWeight
open OAI.NumberTheory.Transcendence PeriodRelations CycleClass

attribute [local instance] CycleIntersection.assemblyStep Transverse.assemblyStep
  Cutting.assemblyStep ProjectiveBundles.assemblyStep TraceThm.assemblyStep
  CompareChern.assemblyStep ChernIdentities.assemblyStep
  ScalarThm.assemblyStep CycleThm.assemblyStep FixedPointThm.assemblyStep
  Deep.Weil.Pencil.NodeResolution.assemblyStep EffectivePlaces.Purity.Geometry.assemblyStep

theorem scalars : ScalarThm.{1,1} := inferInstance
theorem cycles : CycleThm.{1} := inferInstance
theorem fixed_points : FixedPointThm.{1} := inferInstance
theorem pencils : EffectivePlaces.Purity.Geometry := inferInstance

end JSP1045.FrobWeight
#print axioms JSP1045.FrobWeight.scalars
#print axioms JSP1045.FrobWeight.cycles
#print axioms JSP1045.FrobWeight.fixed_points
#print axioms JSP1045.FrobWeight.pencils
