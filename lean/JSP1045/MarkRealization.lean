import JSP1045.MarkCurve
import OAI.NumberTheory.Transcendence.Curves.Dlog
import OAI.NumberTheory.Transcendence.Deep.Artin.BettiProof
import OAI.NumberTheory.Transcendence.Deep.Leading.Extraction
import OAI.NumberTheory.Transcendence.Deep.Leading.LogGammaProof
import OAI.NumberTheory.Transcendence.Eff.DNF
import OAI.NumberTheory.Transcendence.Eff.QE
import OAI.NumberTheory.Transcendence.Geo.Affine.AmbientReduction
import OAI.NumberTheory.Transcendence.Geo.Affine.DetectionForms
import OAI.NumberTheory.Transcendence.Geo.Affine.Jouanolou
import OAI.NumberTheory.Transcendence.Geo.Affine.MarkedProof
import OAI.NumberTheory.Transcendence.Geo.Affine.MarkedReduction
import OAI.NumberTheory.Transcendence.Geo.Affine.SuspensionModel
import OAI.NumberTheory.Transcendence.Geo.Affine.SuspensionSpanProof
import OAI.NumberTheory.Transcendence.Geo.Affine.SuspensionTransfer
import OAI.NumberTheory.Transcendence.Geo.Affine.WLBoundaryProof
import OAI.NumberTheory.Transcendence.Geo.Affine.WLCompact
import OAI.NumberTheory.Transcendence.Geo.Affine.WLSliceProof
import OAI.NumberTheory.Transcendence.Geo.Analytic.Dolbeault
import OAI.NumberTheory.Transcendence.Geo.Analytic.PuncturedProof
import OAI.NumberTheory.Transcendence.Geo.Analytic.RungeVanishing
import OAI.NumberTheory.Transcendence.Geo.Betti.AnRegularProof
import OAI.NumberTheory.Transcendence.Geo.Betti.KunBProof
import OAI.NumberTheory.Transcendence.Geo.Betti.ZonePD
import OAI.NumberTheory.Transcendence.Geo.Betti.ZonePurity
import OAI.NumberTheory.Transcendence.Geo.Betti.ZoneSupport
import OAI.NumberTheory.Transcendence.Geo.Betti.ZoneTrace
import OAI.NumberTheory.Transcendence.Geo.Deligne.BuildComparison
import OAI.NumberTheory.Transcendence.Geo.Deligne.Density
import OAI.NumberTheory.Transcendence.Geo.Deligne.GeometryAssembly
import OAI.NumberTheory.Transcendence.Geo.Deligne.MixedAssembly
import OAI.NumberTheory.Transcendence.Geo.Deligne.PeriodOps
import OAI.NumberTheory.Transcendence.Geo.Kahler.LogPurityProof
import OAI.NumberTheory.Transcendence.Geo.Limit.Approximation
import OAI.NumberTheory.Transcendence.Geo.Log.ComparisonProof
import OAI.NumberTheory.Transcendence.Geo.Log.DivisorProof
import OAI.NumberTheory.Transcendence.Geo.Log.EvalProof
import OAI.NumberTheory.Transcendence.Geo.Log.OpenProof
import OAI.NumberTheory.Transcendence.Geo.Log.ResidueProof
import OAI.NumberTheory.Transcendence.Geo.QC.DirectImage
import OAI.NumberTheory.Transcendence.Geo.QC.GAGAProof
import OAI.NumberTheory.Transcendence.Geo.QC.Projective
import OAI.NumberTheory.Transcendence.Geo.Resolution.Main
import OAI.NumberTheory.Transcendence.Geo.SA.TopologyStep
import OAI.NumberTheory.Transcendence.Lefschetz.HBFiniteProof
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTate
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTheoryProof
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ForgetToQ
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.FrameMixed
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PeriodCross
import OAI.NumberTheory.Transcendence.MumfordTate.Refine.PunchStep
import OAI.NumberTheory.Transcendence.MumfordTate.Refine.RHStep
import OAI.NumberTheory.Transcendence.MumfordTate.Refine.Resolution
import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Skeleton.Existence
import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Skeleton.ThinPullback

/-! Proofs of the geometric input theorems used here. The assembly follows
the indicated steps of OAI.NumberTheory.Transcendence.Proofs.GeometricComparisons,
Proofs.GeometricPeriodFields and PeriodRelations.Proofs.ChernClasses. We only
import the modules proving the required steps. -/
noncomputable section
namespace JSP1045.BettiFrame
open OAI.NumberTheory.Transcendence

private theorem proveSpreadBasicFacts.{«u»} :
    Spread.BasicFacts.{«u»} :=
  @Spread.BasicFacts.assemblyStep.{«u»}

private theorem proveEffectiveEffQE :
    Effective.EffQE :=
  @Effective.EffQE.assemblyStep

private theorem proveGeoSAQE :
    Geo.SA.QE :=
  @Effective.DNF.assemblyStepQE
    (@proveEffectiveEffQE)

private theorem proveGeoSATopology :
    Geo.SATopology :=
  @Geo.SATopology.assemblyStep
    (@proveGeoSAQE)

private theorem proveBettiAnRegular :
    Betti.AnRegular :=
  @Betti.AnRegular.assemblyStep
    (@proveGeoSATopology)

private theorem proveCellHBFinite :
    Cell.HBFinite :=
  @Cell.HBFinite.assemblyStep
    (@proveBettiAnRegular)

private theorem proveAnalyticFilteredComparison :
    Analytic.FilteredComparison :=
  @Analytic.FilteredComparison.assemblyStep

private theorem proveLogSchDivisorFacts :
    LogSch.DivisorFacts :=
  @LogSch.DivisorFacts.assemblyStep

private theorem proveSnPairResidueFacts :
    SnPair.ResidueFacts :=
  @SnPair.assemblyStepResidue
    (@proveLogSchDivisorFacts)

private theorem proveAnalyticPuncturedCalculation :
    Analytic.Punctured.Calculation :=
  @Analytic.Punctured.Calculation.assemblyStep

private theorem proveAnalyticLogPurity :
    Analytic.LogPurity :=
  @Analytic.LogPurity.assemblyStep
    (@proveAnalyticFilteredComparison)
    (@proveLogSchDivisorFacts)
    (@proveSnPairResidueFacts)
    (@proveAnalyticPuncturedCalculation)

private theorem proveQCCohFinite.{«u»} :
    QC.CohFinite.{«u»} :=
  @QC.CohFinite.assemblyStep.{«u»}

private theorem proveLogFamEvalFacts :
    LogFam.EvalFacts :=
  @LogFam.EvalFacts.assemblyStep
    (@proveQCCohFinite.{0})

private theorem proveAnalyticRungeVanishing :
    Analytic.RungeVanishing :=
  @Analytic.RungeVanishing.assemblyStep

private theorem proveQCGAGA :
    QC.GAGA :=
  @QC.GAGA.assemblyStep
    (@proveAnalyticRungeVanishing)

private theorem proveGeoLogOpenComparison :
    Geo.LogOpenComparison :=
  @Geo.LogOpenComparison.assemblyStep
    (@proveLogSchDivisorFacts)

private theorem proveGeoLogComparison :
    Geo.LogComparison :=
  @Geo.LogComparison.assemblyStep
    (@proveLogSchDivisorFacts)
    (@proveLogFamEvalFacts)
    (@proveQCGAGA)
    (@proveGeoLogOpenComparison)

private theorem proveResolution :
    Resolution :=
  @Resolution.assemblyStep

private theorem proveTopSiteLocalSlice.{«a», «b»} :
    TopSite.LocalSlice.{«a», «b»} :=
  @TopSite.LocalSlice.assemblyStep.{«a», «b»}

private theorem proveBettiExcision :
    BettiExcision :=
  @BettiExcision.assemblyStep
    (@proveBettiAnRegular)
    (@proveTopSiteLocalSlice.{0, 0})

private theorem proveDeligneRatioBlowup :
    Deligne.RatioBlowup :=
  @Deligne.RatioBlowup.assemblyStep

private theorem proveSnPairProjectiveInputs :
    SnPair.ProjectiveInputs :=
  @SnPair.ProjectiveInputs.assemblyStep

private theorem proveDeligneValDensity :
    Deligne.ValDensity :=
  @Deligne.ValDensity.assemblyStep
    (@proveResolution)
    (@proveSnPairProjectiveInputs)

private theorem proveGeoDRComparison :
    Geo.DRComparison :=
  @Geo.DRComparison.assemblyStep
    (@proveAnalyticLogPurity)
    (@proveGeoLogComparison)
    (@proveResolution)
    (@proveBettiAnRegular)
    (@proveBettiExcision)
    (@proveTopSiteLocalSlice.{0, 0})
    (@proveDeligneRatioBlowup)
    (@proveDeligneValDensity)

private theorem proveZigComparison :
    ZigComparison :=
  @ZigComparison.assemblyStep
    (@proveBettiAnRegular)

private theorem proveGeoComparison :
    Geo.Comparison :=
  @Geo.Comparison.assemblyStep
    (@proveGeoDRComparison)
    (@proveZigComparison)
    (@proveCellHBFinite)

private theorem proveCubePunchIso.{«vJ», «vC», «uJ», «uC», «u»} :
    Cube.PunchIso.{«vJ», «vC», «uJ», «uC», «u»} :=
  @Cube.PunchIso.assemblyStep.{«vJ», «vC», «uJ», «uC», «u»}

private theorem proveRefineRHBound :
    Refine.RHBound :=
  @Refine.RHBound.assemblyStep
    (@proveBettiExcision)
    (@proveDeligneRatioBlowup)

private theorem proveRefineSmoothAffineResolution :
    Refine.SmoothAffineResolution :=
  @Refine.SmoothAffineResolution.assemblyStep
    (@proveCubePunchIso.{0, 0, 0, (0+1), 0})
    (@proveRefineRHBound)
    (@proveResolution)
    (@proveSnPairProjectiveInputs)
    (@proveDeligneRatioBlowup)

private theorem proveMumfordTateEmptyNatural :
    MumfordTate.EmptyNatural :=
  @MumfordTate.EmptyNatural.assemblyStep
    (@proveGeoComparison)

private theorem proveBettiPurity :
    Betti.Purity :=
  @Betti.Purity.assemblyStep

private theorem proveBettiTracePurity :
    Betti.TracePurity :=
  @Betti.TracePurity.assemblyStep
    (@proveBettiPurity)

private theorem proveBettiSupportProducts :
    Betti.SupportProducts :=
  @Betti.SupportProducts.assemblyStep

private theorem proveBettiPoincare :
    Betti.Poincare :=
  @Betti.Poincare.assemblyStep
    (@proveBettiTracePurity)
    (@proveBettiPurity)
    (@proveBettiSupportProducts)

private theorem proveCellKunB :
    Cell.KunB :=
  @Cell.KunB.assemblyStep
    (@proveBettiAnRegular)

private theorem proveGeoAnalyticFiltered :
    Geo.AnalyticFiltered :=
  @Geo.AnalyticFiltered.assemblyStep
    (@proveAnalyticLogPurity)
    (@proveGeoLogComparison)
    (@proveGeoComparison)
    (@proveDeligneRatioBlowup)
    (@proveDeligneValDensity)

private theorem proveGeoHodgeComparison :
    Geo.HodgeComparison :=
  @Geo.HodgeComparison.assemblyStep
    (@proveGeoAnalyticFiltered)
    (@proveAnalyticLogPurity)

private theorem proveGeoMixed :
    Geo.Mixed :=
  @Geo.Mixed.assemblyStep
    (@proveGeoHodgeComparison)
    (@proveAnalyticLogPurity)

private theorem proveMumfordTateFrameMixed :
    MumfordTate.FrameMixed :=
  @MumfordTate.FrameMixed.assemblyStep
    (@proveGeoMixed)

private theorem proveCellForgetToQ :
    Cell.ForgetToQ :=
  @Cell.ForgetToQ.assemblyStep
    (@proveSpreadBasicFacts.{0})

private theorem proveMumfordTateArchTheory :
    MumfordTate.ArchTheory :=
  @MumfordTate.ArchTheory.assemblyStep
    (@proveMumfordTateFrameMixed)
    (@proveMumfordTateEmptyNatural)
    (@proveCellForgetToQ)

private theorem proveWeakLefschetzAffine :
    WeakLefschetz.Affine :=
  @WeakLefschetz.Affine.assemblyStep
    (@proveGeoComparison)

private theorem proveWeakLefschetzCompact :
    WeakLefschetz.Compact :=
  @WeakLefschetz.Compact.assemblyStep
    (@proveBettiPoincare)
    (@proveBettiAnRegular)
    (@proveWeakLefschetzAffine)

private theorem proveWeakLefschetzBoundary :
    WeakLefschetz.Boundary :=
  @WeakLefschetz.Boundary.assemblyStep
    (@proveBettiPurity)
    (@proveBettiAnRegular)
    (@proveWeakLefschetzCompact)

private theorem proveWeakLefschetzStrongSlice :
    WeakLefschetz.StrongSlice :=
  @WeakLefschetz.StrongSlice.assemblyStep
    (@proveResolution)
    (@proveWeakLefschetzBoundary)

private theorem proveWeakLefschetzSlice :
    WeakLefschetz.Slice :=
  @WeakLefschetz.Slice.assemblyStep
    (@proveWeakLefschetzStrongSlice)

private theorem proveTopAffineSuspensionSpan :
    TopAffine.SuspensionSpan :=
  @TopAffine.SuspensionSpan.assemblyStep
    (@proveGeoSATopology)
    (@proveBettiExcision)

private theorem proveTopAffineSuspensionTransfer :
    TopAffine.SuspensionTransfer :=
  @TopAffine.SuspensionTransfer.assemblyStep
    (@proveTopAffineSuspensionSpan)

private theorem proveTopAffineSuspensionModel :
    TopAffine.SuspensionModel :=
  @TopAffine.SuspensionModel.assemblyStep

private theorem proveTopAffineWeakJouanolou :
    TopAffine.WeakJouanolou :=
  @TopAffine.WeakJouanolou.assemblyStep

private theorem proveTopAffineAmbientReduction :
    TopAffine.AmbientReduction :=
  @TopAffine.AmbientReduction.assemblyStep
    (@proveBettiExcision)

private theorem proveTopAffineMarkedReduction :
    TopAffine.MarkedReduction :=
  @TopAffine.MarkedReduction.assemblyStep
    (@proveResolution)
    (@proveBettiExcision)
    (@proveTopAffineWeakJouanolou)
    (@proveTopAffineAmbientReduction)

private theorem proveTopAffinePairInduction :
    TopAffine.PairInduction :=
  @TopAffine.PairInduction.assemblyStep
    (@proveTopAffineMarkedReduction)
    (@proveTopAffineSuspensionModel)
    (@proveTopAffineSuspensionTransfer)

private theorem proveGmPeriodDlog :
    GmPeriodDlog :=
  @GmPeriodDlog.assemblyStep
    (@proveGeoComparison)

private theorem proveGeoLogGammaInj :
    Geo.LogGammaInj :=
  @Geo.LogGammaInj.assemblyStep
    (@proveLogSchDivisorFacts)

private theorem proveMumfordTateArchTateTheory :
    MumfordTate.ArchTateTheory :=
  @MumfordTate.ArchTateTheory.assemblyStep
    (@proveMumfordTateArchTheory)
    (@proveGmPeriodDlog)
    (@proveGeoLogGammaInj)

private theorem proveGeoExtraction :
    Geo.Extraction :=
  @Geo.Extraction.assemblyStep
    (@proveResolution)
    (@proveSnPairProjectiveInputs)
    (@proveGeoLogGammaInj)
    (@proveGeoHodgeComparison)

private theorem provePeriodRelationsFinitePlacesSkeletonThinPull :
    PeriodRelations.FinitePlaces.Skeleton.ThinPull :=
  @PeriodRelations.FinitePlaces.Skeleton.ThinPull.assemblyStep
    (@proveGeoComparison)

private theorem provePeriodRelationsFinitePlacesSkeletonCovered :
    PeriodRelations.FinitePlaces.Skeleton.Covered :=
  @PeriodRelations.FinitePlaces.Skeleton.Covered.assemblyStep
    (@proveBettiExcision)
    (@proveResolution)
    (@proveRefineSmoothAffineResolution)
    (@proveWeakLefschetzBoundary)
    (@provePeriodRelationsFinitePlacesSkeletonThinPull)


private theorem proveHarvest : PeriodRelations.Premeasurement.Harvest :=
  @affineHarvest proveCellHBFinite proveCellKunB proveResolution proveBettiAnRegular
    proveBettiPoincare proveTopAffinePairInduction proveTopAffineSuspensionTransfer
    proveTopAffineSuspensionModel proveWeakLefschetzAffine proveWeakLefschetzSlice
    (PeriodRelations.Marked.FullCover.assemblyStep provePeriodRelationsFinitePlacesSkeletonCovered)

attribute [local instance] proveGeoMixed proveResolution proveGeoExtraction proveMumfordTateArchTateTheory
open AlgebraicGeometry CategoryTheory Cell Groups

/-- The marked structure at every complex point is a rational mixed Hodge
subquotient of one Tate twist of the top cohomology of a smooth affine
complex variety. -/
theorem pointwise_affine {G : AGp (Sp ℂ)} (d : G.SemiData) (u : LieG G) :
    ∃ (A : SchFT ℂ) (r l : ℕ) (b : (single A).BBasis (.id ℂ) r (Fin l)) (t : ℤ)
      (M : MHS (Fin l)), Smooth A.π ∧ IsAffine A.X ∧ (∀ z, A.π.rdim z = r) ∧
      ((data d).homology.markedMHS u).Subquotient M ∧
      (∀ w, M.W w = (Frames.ofB b).W (w + 2*t)) ∧
      (∀ p, M.F p = (Frames.ofB b).F (p+t)) :=
  marked_affine d proveHarvest u

theorem affine_over {k : Type} [Field k] [CharZero k] {s : k →+* ℂ}
    {G : AGp (Sp ℂ)} (d : G.SemiData) {H : AGp (Sp k)} (D : H.SemiData)
    (a : AGp.Cart (Sp.map s) G H) (y : H.ratPt) {u : LieG G} (hu : G.exp q u = a.liftRat y) :
    ∃ (F : PeriodRelations.Premeasurement.Farm s) (l : ℕ)
      (b : (single F.A).BBasis s F.d (Fin l)) (t : ℤ)
      (M : MHS (Fin l)), ((data d).homology.markedMHS u).Subquotient M ∧
      (∀ w, M.W w = (Frames.ofB b).W (w + 2*t)) ∧
      (∀ p, M.F p = (Frames.ofB b).F (p+t)) :=
  marked_affine_over d D a y proveHarvest hu

open Module PeriodBounds.GeometricFamilies

/-- Degree-one curve realization with injective markings, including at zero. -/
theorem pointwise_curve {G : AGp (Sp ℂ)} (d : G.SemiData) (v : LieG G) :
    ∃ (U : SchFT ℂ) (u : Option (Fin 1) → (SFT.base (Sp ℂ) ⟶ U))
      (l : ℕ) (b : (U.markCell u).BBasis (.id ℂ) 1 (Fin l)),
      Smooth U.π ∧ (∀ y, U.π.rdim y = 1) ∧ IsAffine U.X ∧
      Function.Injective u ∧ Source (U.markCell u) ∧
      ((data d).homology.markedMHS v).Subquotient (Frames.ofB b).mhs.dual :=
  marked_curve proveTopAffineWeakJouanolou proveWeakLefschetzSlice d v

/-- The same realization on a smooth affine family with projective SNC compactification over a finite-type rational model. -/
theorem pointwise_spread {G : AGp (Sp ℂ)}
    (d : G.SemiData) (u : LieG G) (coeff : Finset ℂ) :
    ∃ (A : Subalgebra ℚ ℂ) (_ : Algebra.FiniteType ℚ A) (Q : SNC A)
      (r l : ℕ) (B : Basis (Fin l) ℚ ((single Q.U).HB (Sp.pt A.val.toRingHom) ℚ r))
      (t : ℤ) (N M : MHS (Fin l)),
      (∀ a ∈ coeff, a ∈ A) ∧ Source (.single Q.U) ∧ IsAffine Q.U.X ∧
      (∀ z, Q.U.π.rdim z = r) ∧ FitsMHS (Sp.pt A.val.toRingHom) B N ∧
      (∀ w, M.W w = N.W (w + 2*t)) ∧ (∀ p, M.F p = N.F (p+t)) ∧
      ((data d).homology.markedMHS u).Subquotient M :=
  spread_marked proveHarvest d u coeff

theorem inputMixed : Geo.Mixed := proveGeoMixed
theorem inputFrame : MumfordTate.FrameMixed := proveMumfordTateFrameMixed
theorem inputLog : LogFam.EvalFacts := proveLogFamEvalFacts
theorem inputResolution : Resolution := proveResolution
theorem inputExtraction : Geo.Extraction := proveGeoExtraction
theorem inputComparison : Geo.Comparison := proveGeoComparison

end JSP1045.BettiFrame

#print axioms JSP1045.BettiFrame.pointwise_affine
#print axioms JSP1045.BettiFrame.affine_over

#print axioms JSP1045.BettiFrame.pointwise_spread

#print axioms JSP1045.BettiFrame.pointwise_curve
