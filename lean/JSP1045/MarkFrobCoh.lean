import JSP1045.MarkFrobTubes
import OAI.NumberTheory.Transcendence.Geo.Betti.ZonePurity
import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Frame
import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Thom
import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Projective
import OAI.NumberTheory.Transcendence.PeriodRelations.EtaleProjective
import OAI.NumberTheory.Transcendence.PeriodRelations.EtaleSupport.PrimeClass
import OAI.NumberTheory.Transcendence.PeriodRelations.EtaleSupport.Purity
import OAI.NumberTheory.Transcendence.PeriodRelations.CompactSupports.Etale
import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.WeakLefschetz
import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.ProperKunneth
import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.AdicPurity

/-! Purity, finiteness and the cycle orientation of étale cohomology. -/
namespace JSP1045.FrobWeight
open OAI.NumberTheory.Transcendence PeriodRelations CycleClass FinitePlaces.EtaleRealization

attribute [local instance] MarkArtin.kit regular smooth_generic
  homotopy line_generator continuous proper_bc integral_bc
  Betti.ThetaPurity.assemblyStep Betti.Purity.assemblyStep
  Picard.ChernLaws.assemblyStep Picard.ChernThom.assemblyStep
  Picard.Projective.assemblyStep EtaleBundleFormula.assemblyStep

theorem bundle_formula : EtaleBundleFormula := inferInstance

attribute [local instance] bundle_formula LocalEtaleClass.assemblyStep
  CompactSupports.EtSetup.assemblyStep FinitenessPD.AffineDuality.assemblyStep
  Purity.assemblyStep Finiteness.assemblyStep

theorem local_class : LocalEtaleClass := inferInstance
theorem cohomology_finite : Finiteness := inferInstance
theorem affine_duality : FinitenessPD.AffineDuality := inferInstance
theorem purity : Purity := inferInstance

attribute [local instance] local_class cohomology_finite
  Kunneth.assemblyStep EtaleOrientation.assemblyStep

theorem orientation : EtaleOrientation := inferInstance

attribute [local instance] affine_vanishing WeakLefschetz.assemblyStep

theorem weak_lefschetz : WeakLefschetz := inferInstance

end JSP1045.FrobWeight
#print axioms JSP1045.FrobWeight.orientation
#print axioms JSP1045.FrobWeight.local_class
#print axioms JSP1045.FrobWeight.weak_lefschetz
