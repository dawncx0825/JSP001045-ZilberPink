import JSP1045.PrymPolarInput
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTate
import OAI.NumberTheory.Transcendence.Groups.RSys.Readable

/-! For a smooth projective fiber, the polarization is rational on
Betti coordinates and defined on de Rham coordinates over the residue
field, with its Tate factor. -/
noncomputable section
namespace JSP1045.Prym
open AlgebraicGeometry OAI.NumberTheory.Transcendence
open MumfordTate Groups Cell BettiFrame
attribute [local instance] inputComparison inputFrame arch_input
  Effective.EffQE.assemblyStep Effective.DNF.assemblyStepQE Geo.SATopology.assemblyStep
  Betti.AnRegular.assemblyStep Cell.HBFinite.assemblyStep LogSch.DivisorFacts.assemblyStep
  GmPeriodDlog.assemblyStep Geo.LogGammaInj.assemblyStep ArchTateTheory.assemblyStep

theorem arch_tate : ArchTateTheory := inferInstance

theorem polar_frame {K : Type} [Field K] {s : K →+* ℂ}
    {n : Type} [Fintype n] [DecidableEq n]
    (X : SchFT K) [Smooth X.π] [IsProjective X.π] (i : ℤ)
    (r : (single X).Frames s i n) {L : IntermediateField ℚ ℂ} (h : LandsIn s L) :
    (r.arch L).Polarizable weilParam ((archTate L).linePow (-i)) := by
  have g := (projective_polar.polarizes s).polarizable X i r.b
  exact RSys.Polarizable.of_reads g (r.reads_arch h) ((reads_archTate h).linePow _)

end JSP1045.Prym
#print axioms JSP1045.Prym.polar_frame
