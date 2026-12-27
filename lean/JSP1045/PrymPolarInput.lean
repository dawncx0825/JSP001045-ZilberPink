import JSP1045.MarkRealization
import OAI.NumberTheory.Transcendence.Geo.Analytic.DrCmpProof
import OAI.NumberTheory.Transcendence.Geo.Affine.WLCompact
import OAI.NumberTheory.Transcendence.Geo.Betti.ProjectiveProof
import OAI.NumberTheory.Transcendence.Geo.Kahler.PolarProof
import OAI.NumberTheory.Transcendence.Geo.Kahler.HodgePolarProof

/-! Unconditional polarization over the field of definition for a
single smooth projective fiber. -/
noncomputable section
namespace JSP1045.Prym
open AlgebraicGeometry OAI.NumberTheory.Transcendence
open MumfordTate Groups Cell
open BettiFrame

attribute [local instance] inputMixed inputComparison inputFrame
  Spread.BasicFacts.assemblyStep Effective.EffQE.assemblyStep Effective.DNF.assemblyStepQE
  Geo.SATopology.assemblyStep Betti.AnRegular.assemblyStep Cell.HBFinite.assemblyStep
  Betti.Purity.assemblyStep Betti.TracePurity.assemblyStep Betti.SupportProducts.assemblyStep
  Betti.Poincare.assemblyStep
  Analytic.SmoothResolution.assemblyStep Analytic.DrCmp.assemblyStep
  Analytic.FilteredComparison.assemblyStep MumfordTate.EmptyNatural.assemblyStep
  Cell.ForgetToQ.assemblyStep MumfordTate.ArchTheory.assemblyStep

theorem arch_input : ArchTheory := inferInstance

theorem projective_polar : HodgePolar := by
  have r : Betti.ProjectiveRanks := Betti.ProjectiveRanks.assemblyStep Betti.PDContract.assemblyStep
  exact HodgePolar.assemblyStep (Betti.PolarFromWeil.assemblyStep r) r

theorem projective_form {K : Type} [Field K] (s : K →+* ℂ)
    (X : SchFT K) [Smooth X.π] [IsProjective X.π] (i : ℤ) :
    ∃ B, Gauge.Polar (hodgeGauge s weilParam) X i B :=
  (projective_polar.polarizes s).exists_polar X i

end JSP1045.Prym
#print axioms JSP1045.Prym.projective_form
