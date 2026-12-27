import JSP1045.MarkArtin
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.SmoothGeneric

/-! Comparison and base-change theorems used at the finite place. -/
noncomputable section
namespace JSP1045.FrobWeight
open OAI.NumberTheory.Transcendence

attribute [local instance] MarkArtin.kit
  Spread.BasicFacts.assemblyStep Analytic.Connectivity.assemblyStep
  Effective.EffQE.assemblyStep Effective.DNF.assemblyStepQE Geo.SATopology.assemblyStep
  Betti.AnRegular.assemblyStep Resolution.assemblyStep TopSite.LocalSlice.assemblyStep
  BettiExcision.assemblyStep SchFTInduction.ChartFacts.assemblyStep
  ResolutionInduction.HeightFacts.assemblyStep ResolutionInduction.assemblyStep SchFTInduction.assemblyStep
  EtCoherence.assemblyStep SiteTower.Continuity.assemblyStep EtLocalBC.assemblyStep
  EtIntegralBC.assemblyStep EtRpushContinuous.assemblyStep EtCompareDevissage.assemblyStep
  EtCompareChow.assemblyStep StrictIntegral.assemblyStep Deep.PBC.LineSpecialization.assemblyStep
  Deep.PBC.assemblyStepPBC Et.assemblyStepExcision EtBettiOneExists.assemblyStep
  EtHasLineSymbol.assemblyStep EtHasLineGenerator.assemblyStep EtHomotopy.assemblyStep
  EtFinite.assemblyStep EtLineLocalSurj.assemblyStep SmoothGeneric.assemblyStep

theorem regular : Betti.AnRegular := inferInstance
theorem coherent : EtCoherence := inferInstance
theorem continuous.{u,v,w,a,b} : SiteTower.Continuity.{u,v,w,a,b} := inferInstance
theorem devissage.{u,v} : EtCompareDevissage.{u,v} := inferInstance
theorem integral_bc.{u} : EtIntegralBC.{u} := inferInstance
theorem proper_bc.{u} : EtProperBaseChange.{u} := inferInstance
theorem excision.{u} : EtExcision.{u} := inferInstance
attribute [local instance] proper_bc excision integral_bc
theorem homotopy : EtHomotopy := inferInstance
theorem line_generator : EtHasLineGenerator := inferInstance
theorem et_finite : EtFinite := inferInstance
theorem smooth_generic : SmoothGeneric := inferInstance

end JSP1045.FrobWeight
#print axioms JSP1045.FrobWeight.smooth_generic
#print axioms JSP1045.FrobWeight.et_finite
