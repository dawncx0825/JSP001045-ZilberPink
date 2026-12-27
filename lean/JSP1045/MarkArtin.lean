/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/
  OAI/NumberTheory/Transcendence/Proofs/{GeometricComparisons,GeometricPeriodFields,
    JointPeriods,CurvePeriodFoundations,LogarithmIndependence}.lean
  OAI/NumberTheory/Transcendence/IteratedPeriods/Etale/Realization.lean
  OAI/NumberTheory/Transcendence/PeriodBounds/GeometricFamilies/{ConnectingMapsProofs,
    FunctorialityProofs}.lean
Changes for JSP1045. Independent assembly of the singular and étale
comparison results needed for marked families.
-/
import OAI.NumberTheory.Transcendence.Curves.Connectivity
import OAI.NumberTheory.Transcendence.Curves.Cover.Descent
import OAI.NumberTheory.Transcendence.Curves.Localization.Trace
import OAI.NumberTheory.Transcendence.Curves.Paths.Affine
import OAI.NumberTheory.Transcendence.Curves.Paths.Cuts
import OAI.NumberTheory.Transcendence.Curves.Paths.KillOne
import OAI.NumberTheory.Transcendence.Curves.Shrink
import OAI.NumberTheory.Transcendence.Deep.Artin.BettiProof
import OAI.NumberTheory.Transcendence.Deep.Artin.Curve
import OAI.NumberTheory.Transcendence.Deep.Artin.Full
import OAI.NumberTheory.Transcendence.Deep.Artin.IntegralProof
import OAI.NumberTheory.Transcendence.Deep.Artin.Proper
import OAI.NumberTheory.Transcendence.Deep.Et.CellCont
import OAI.NumberTheory.Transcendence.Deep.Et.CellContinuous
import OAI.NumberTheory.Transcendence.Deep.Et.Coherence
import OAI.NumberTheory.Transcendence.Deep.Et.Finite
import OAI.NumberTheory.Transcendence.Deep.Et.FiniteProof
import OAI.NumberTheory.Transcendence.Deep.Et.IntegralBC
import OAI.NumberTheory.Transcendence.Deep.Et.LocalBC
import OAI.NumberTheory.Transcendence.Deep.Et.LocalSpec
import OAI.NumberTheory.Transcendence.Deep.PBC.Devissage
import OAI.NumberTheory.Transcendence.Deep.PBC.PointNorm
import OAI.NumberTheory.Transcendence.Deep.PBC.ProperBC
import OAI.NumberTheory.Transcendence.Deep.PBC.SpecialVanishing
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Arch
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.ChartFacts
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Formula
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.HeightFacts
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Hyperplane
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.InductionProof
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Symbol
import OAI.NumberTheory.Transcendence.Eff.DNF
import OAI.NumberTheory.Transcendence.Eff.QE
import OAI.NumberTheory.Transcendence.Geo.An.Connectivity
import OAI.NumberTheory.Transcendence.Geo.An.EtaleStep
import OAI.NumberTheory.Transcendence.Geo.Betti.AnRegular
import OAI.NumberTheory.Transcendence.Geo.Betti.AnRegularProof
import OAI.NumberTheory.Transcendence.Geo.Limit.Approximation
import OAI.NumberTheory.Transcendence.Geo.Point.Limits
import OAI.NumberTheory.Transcendence.Geo.Point.Yoneda
import OAI.NumberTheory.Transcendence.Geo.QC.DirectImage
import OAI.NumberTheory.Transcendence.Geo.RET.Proof
import OAI.NumberTheory.Transcendence.Geo.RET.Spec
import OAI.NumberTheory.Transcendence.Geo.Resolution.Main
import OAI.NumberTheory.Transcendence.Geo.SA.TopologyStep
import OAI.NumberTheory.Transcendence.Geo.Topos.ContinuityProof
import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.BettiChartComparison
import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.BettiEtaleComparison
import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.BettiTrivializationCover
import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.PointedEffacement
import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.SmoothFiberExactness
import OAI.NumberTheory.Transcendence.Lefschetz.CellProofs
import OAI.NumberTheory.Transcendence.Lefschetz.HBFiniteProof
import OAI.NumberTheory.Transcendence.Lefschetz.StiffGeometryProof
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FiniteMapsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Naturality
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Realization
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.TransportProof
noncomputable section
namespace JSP1045.MarkArtin
open OAI.NumberTheory.Transcendence

private theorem proveSpreadBasicFacts.{«u»} :
    Spread.BasicFacts.{«u»} :=
  @Spread.BasicFacts.assemblyStep.{«u»}

private theorem proveAnalyticConnectivity :
    Analytic.Connectivity :=
  @Analytic.Connectivity.assemblyStep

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

private theorem proveZigComparison :
    ZigComparison :=
  @ZigComparison.assemblyStep
    (@proveBettiAnRegular)

private theorem proveSchFTInductionChartFacts :
    SchFTInduction.ChartFacts :=
  @SchFTInduction.ChartFacts.assemblyStep

private theorem proveResolutionInductionHeightFacts :
    ResolutionInduction.HeightFacts :=
  @ResolutionInduction.HeightFacts.assemblyStep

private theorem proveResolutionInduction :
    ResolutionInduction :=
  @ResolutionInduction.assemblyStep
    (@proveResolutionInductionHeightFacts)
    (@proveResolution)

private theorem proveSchFTInduction :
    SchFTInduction :=
  @SchFTInduction.assemblyStep
    (@proveSchFTInductionChartFacts)
    (@proveResolution)
    (@proveResolutionInduction)

private theorem proveEtCoherence :
    EtCoherence :=
  @EtCoherence.assemblyStep
    (@proveSpreadBasicFacts.{0})

private theorem proveSiteTowerContinuity.{«u», «v», «w», «a», «b»} :
    SiteTower.Continuity.{«u», «v», «w», «a», «b»} :=
  @SiteTower.Continuity.assemblyStep.{«u», «v», «w», «a», «b»}

private theorem proveEtLocalBC.{«u»} :
    EtLocalBC.{«u»} :=
  @EtLocalBC.assemblyStep.{«u»}
    (@proveEtCoherence)
    (@proveSiteTowerContinuity.{(0+1), (0+1), 0, «u», «u»})

private theorem proveEtIntegralBC.{«u»} :
    EtIntegralBC.{«u»} :=
  @EtIntegralBC.assemblyStep.{«u»}
    (@proveEtLocalBC.{«u»})
    (@proveEtLocalBC.{(max (0+1) «u»)})

private theorem proveEtRpushContinuous.{«u», «v»} :
    EtRpushContinuous.{«u», «v»} :=
  @EtRpushContinuous.assemblyStep.{«u», «v»}
    (@proveEtLocalBC.{«u»})
    (@proveSiteTowerContinuity.{(0+1), (0+1), «v», «u», «u»})

private theorem proveEtCompareDevissage.{«u», «v»} :
    EtCompareDevissage.{«u», «v»} :=
  @EtCompareDevissage.assemblyStep.{«u», «v»}
    (@proveSiteTowerContinuity.{(0+1), (0+1), (max (0+1) «u»), (max (0+1) «u»), (max (0+1) «u»)})
    (@proveSiteTowerContinuity.{(0+1), (0+1), 0, «u», «u»})
    (@proveEtIntegralBC.{(max (0+1) «u»)})
    (@proveEtRpushContinuous.{(max (0+1) «u»), (max (0+1) «u»)})

private theorem proveEtCompareChow.{«u», «v»} :
    EtCompareChow.{«u», «v»} :=
  @EtCompareChow.assemblyStep.{«u», «v»}
    (@proveSiteTowerContinuity.{(0+1), (0+1), (max (0+1) «u»), (max (0+1) «u»), (max (0+1) «u»)})
    (@proveEtRpushContinuous.{(max (0+1) «u»), (max (0+1) «u»)})
    (@proveEtIntegralBC.{(max (0+1) «u»)})

private theorem proveStrictIntegral :
    StrictIntegral :=
  @StrictIntegral.assemblyStep

private theorem proveDeepPBCLineSpecialization.{«u»} :
    Deep.PBC.LineSpecialization.{«u»} :=
  @Deep.PBC.LineSpecialization.assemblyStep.{«u»}
    (@proveStrictIntegral)
    (@proveEtCoherence)
    (@proveEtIntegralBC.{0})
    (@proveEtIntegralBC.{«u»})
    (@proveEtCompareDevissage.{«u», (0+1)})
    (@proveSiteTowerContinuity.{(0+1), (0+1), 0, 0, 0})
    (@proveSiteTowerContinuity.{(0+1), (0+1), 0, «u», «u»})
    (@proveSiteTowerContinuity.{(0+1), (0+1), (max (0+1) «u»), (max (0+1) «u»), (max (0+1) «u»)})

private theorem proveEtProperBaseChange.{«u»} :
    EtProperBaseChange.{«u»} :=
  @Deep.PBC.assemblyStepPBC.{«u»}
    (@proveEtCompareDevissage.{«u», (0+1)})
    (@proveEtCompareChow.{«u», (0+1)})
    (@proveEtIntegralBC.{(max (0+1) «u»)})
    (@proveDeepPBCLineSpecialization.{(max (0+1) «u»)})
    (@proveEtLocalBC.{(max (0+1) «u»)})
    (@proveEtLocalBC.{«u»})
    (@proveSiteTowerContinuity.{(0+1), (0+1), 0, «u», «u»})
    (@proveSiteTowerContinuity.{(0+1), (0+1), (max (0+1) «u»), (max (0+1) «u»), (max (0+1) «u»)})

private theorem proveEtExcision.{«u»} :
    EtExcision.{«u»} :=
  @Et.assemblyStepExcision.{«u»}
    (@proveEtProperBaseChange.{«u»})
    (@proveEtIntegralBC.{«u»})

private theorem proveEtaleAnFacts :
    EtaleAnFacts :=
  @EtaleAnFacts.assemblyStep

private theorem proveEtBettiOneExists :
    EtBettiOneExists :=
  @EtBettiOneExists.assemblyStep
    (@proveEtaleAnFacts)
    (@proveZigComparison)

private theorem proveEtHasLineSymbol :
    EtHasLineSymbol :=
  @EtHasLineSymbol.assemblyStep
    (@proveEtBettiOneExists)

private theorem proveEtHasLineGenerator :
    EtHasLineGenerator :=
  @EtHasLineGenerator.assemblyStep
    (@proveEtExcision.{0})
    (@proveEtProperBaseChange.{0})
    (@proveEtHasLineSymbol)

private theorem proveEtHomotopy :
    EtHomotopy :=
  @EtHomotopy.assemblyStep
    (@proveEtIntegralBC.{(0+1)})
    (@proveEtProperBaseChange.{0})
    (@proveEtHasLineGenerator)

private theorem proveCurvesFreeLine :
    Curves.FreeLine :=
  @Curves.Bipartite.assemblyStepFreeLine

private theorem proveCurvesKernelSeparatorClaim.{«u»} :
    Curves.Kernel.SeparatorClaim.{«u»} :=
  @Curves.Kernel.SeparatorClaim.assemblyStep.{«u»}

private theorem proveCurvesCoverRET :
    Curves.Cover.RET :=
  @Curves.Cover.RET.assemblyStep
    (@proveCurvesFreeLine)
    (@proveCurvesKernelSeparatorClaim.{0})

private theorem proveCurvesCurveCoord :
    Curves.CurveCoord :=
  @Curves.CurveCoord.assemblyStep

private theorem proveCurvesCurveTopo :
    Curves.CurveTopo :=
  @Curves.CurveTopo.assemblyStep
    (@proveCurvesCurveCoord)

private theorem proveCurvesCurveKillOne :
    Curves.CurveKillOne :=
  @Curves.CurveKillOne.assemblyStep
    (@proveCurvesCoverRET)
    (@proveCurvesCurveTopo)
    (@proveCellHBFinite)

private theorem proveCurvesShrinking :
    Curves.Shrinking :=
  @Curves.Shrinking.assemblyStep

private theorem proveCurvesCurveVanish :
    Curves.CurveVanish :=
  @Curves.CurveVanish.assemblyStep
    (@proveCurvesCurveTopo)
    (@proveCurvesShrinking)

private theorem proveArtinCurve :
    ArtinCurve :=
  @ArtinCurve.assemblyStep
    (@proveAnalyticConnectivity)
    (@proveCurvesCurveKillOne)
    (@proveCurvesCurveVanish)
    (@proveBettiAnRegular)
    (@proveTopSiteLocalSlice.{0, 0})

private theorem proveArtinProper.{«u»} :
    ArtinProper.{«u»} :=
  @ArtinProper.assemblyStep.{«u»}
    (@proveArtinCurve)
    (@proveEtProperBaseChange.{0})
    (@proveEtProperBaseChange.{«u»})
    (@proveEtProperBaseChange.{(max (0+1) «u»)})
    (@proveEtCompareDevissage.{(max (0+1) «u»), 0})
    (@proveEtCompareDevissage.{«u», 0})
    (@proveEtCompareChow.{«u», 0})

private theorem proveArtinComparison :
    ArtinComparison :=
  @ArtinComparison.assemblyStep
    (@proveSchFTInduction)
    (@proveEtHomotopy)
    (@proveEtExcision.{0})
    (@proveBettiAnRegular)
    (@proveBettiExcision)
    (@proveEtaleAnFacts)
    (@proveArtinProper.{0})

private theorem proveArtinKit :
    ArtinKit :=
  @ArtinKit.assemblyStep
    (@proveArtinComparison)
    (@proveZigComparison)
    (@proveEtaleAnFacts)
    (@proveCellHBFinite)

private theorem proveEtCellContinuous.{«v»} :
    EtCellContinuous.{«v»} :=
  @EtCellContinuous.assemblyStep.{«v»}
    (@proveEtCoherence)
    (@proveSiteTowerContinuity.{(0+1), (0+1), 0, «v», «v»})

private theorem proveBettiAnalyticMoves :
    Betti.AnalyticMoves :=
  @Betti.AnalyticMoves.assemblyStep

private theorem proveBettiStiffTopology :
    Betti.StiffTopology :=
  @Betti.StiffTopology.assemblyStep

private theorem proveBettiStiffGeometry :
    Betti.StiffGeometry :=
  @Betti.StiffGeometry.assemblyStep
    (@proveBettiAnalyticMoves)
    (@proveBettiStiffTopology)

private theorem proveEtFinite :
    EtFinite :=
  @EtFinite.assemblyStep
    (@proveSpreadBasicFacts.{0})
    (@proveEtCoherence)
    (@proveSiteTowerContinuity.{(0+1), (0+1), 0, 0, 0})
    (@proveArtinComparison)
    (@proveZigComparison)
    (@proveCellHBFinite)

private theorem proveAnalyticFiniteRET :
    Analytic.FiniteRET :=
  @Analytic.FiniteRET.assemblyStep
    (@proveAnalyticConnectivity)
    (@proveSpreadBasicFacts.{0})
    (@proveCurvesFreeLine)
    (@proveCurvesCoverRET)

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Cell Analytic IteratedPeriods.Etale
open PeriodBounds.GeometricFamilies

lemma nonempty_bettiTrivialization_pull {S T : Scheme.{0}} {A : Cell (SFT S)} {B : Cell (SFT T)}
    {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]
    {d : C(P, S.pt ℂ)} {e : C(Q, T.pt ℂ)} {ha : A.Stiff (SFT.anOver _) d}
    {hb : B.Stiff (SFT.anOver _) e} {R : Type} [Ring R] {i : ℤ} {u : T ⟶ S}
    {f : Along B A u} (hf : f.IsCart) (v : C(Q, P))
    (h : ∀ z, u.pt (e z) = d (v z)) :
    Nonempty (BettiTrivialization A _ _ R ha i) → Nonempty (BettiTrivialization B _ _ R hb i) := by
  rintro ⟨E⟩
  let c z := LinearEquiv.ofBijective _ (hf.bijective_pullB R i (h z))
  refine ⟨⟨E.M,E.finite,fun z => (c z).symm.toAddEquiv.trans (E.eqv (v z)),?_⟩⟩
  intro a b p x
  obtain ⟨x,rfl⟩ := (c a).surjective x
  have r : hb.tr R i p (c a x) = c b (ha.tr R i (p.map v) x) := by
    rw [ha.tr_map]
    exact (f.pullB_tr R i hb (ha.comp v) h p x).symm
  change E.eqv _ ((c b).symm _) = E.eqv _ ((c a).symm _)
  rw [r, (c a).symm_apply_apply, (c b).symm_apply_apply, E.tr]


lemma bettiLocalExactness_of_smooth_base [ArtinKit] [FiniteRET]
    {K : Type} [Field K] [IsAlgClosed K] [Countable K] (h : PointedEffacement K)
    {s : (Sp K).pt ℂ} {X T : SchFT K} [Smooth X.π]
    {A : Cell (SFT X.X)} (ha : BettiStiff A) {B : Cell (SFT T.X)}
    (u : T ⟶ X) {f : Along B A u.hom} (hf : f.IsCart)
    (x : T.pt s) (m : ℕ) [NeZero m] (i : ℤ) :
    BettiLocalExactness B (ZMod m) i x := by
  obtain ⟨r,b⟩ := (Set.finite_range B.deg).bddBelow
  obtain ⟨Y,g,y,et,e,p⟩ := exists_trivializingEtaleCover ha m (Set.Icc r i) (mapComplexFiber u x)
  let q := pullback.fst u g
  let v := pullback.snd u g
  have sq : IsPullback q.hom v.hom u.hom g.hom := SFT.pullback_hom u g
  have : Etale q.hom := MorphismProperty.of_isPullback sq.flip et
  obtain ⟨z,rfl⟩ : x ∈ Set.range (mapComplexFiber q) := by
    let hz : u.hom.pt x.val = g.hom.pt y.val := congrArg Subtype.val e.symm
    refine ⟨⟨sq.ptLift _ _ hz, ?_⟩, Subtype.ext (sq.ptLift_fst (e := hz) .. )⟩
    rw [← q.over, Scheme.pt.pt_comp, sq.ptLift_fst]; exact x.property
  apply bettiLocalExactness q h (ha.pull hf) z r (fun j => b (Set.mem_range_self j))
  intro k lo hi
  exact nonempty_bettiTrivialization_pull (ha := ha.comp (mapIntoComplexPoints (s := s) g)) hf (mapComplexFiber v) (fun t => sq.pt_comm t.val) (p k ⟨lo,hi⟩)


lemma geometricFiberExactness [ArtinKit] [FiniteRET] [EtIntegralBC.{0}] [Betti.AnRegular] :
    GeometricFiberExactness := by
  intro K _ _ _ S _ p _ A ha T u _ B f hf m _ i x
  have : IsSFT p := {}
  let X : SchFT K := ⟨_,p⟩
  have : Smooth X.π := inferInstanceAs (Smooth p)
  let Y : SchFT K := ⟨_, u ≫ p⟩
  exact (bettiLocalExactness_of_smooth_base PointedEffacement.holds ha (⟨u,rfl⟩ : Y ⟶ X) hf
    (⟨x,rfl⟩ : Y.pt (Y.π.pt x)) m i).fiberExactness

private theorem cohomologyTheory [ArtinKit] [FiniteRET]
    [EtIntegralBC.{0}] [Betti.AnRegular] [EtCellContinuous.{0}] [EtFinite] :
    CohomologyTheory :=
  CohomologyTheory.of_geometricFiberExactness geometricFiberExactness

theorem kit : ArtinKit := proveArtinKit

theorem family : IteratedPeriods.Etale.CohomologyTheory :=
  @cohomologyTheory proveArtinKit proveAnalyticFiniteRET proveEtIntegralBC
    proveBettiAnRegular proveEtCellContinuous proveEtFinite

theorem laws : BettiMarkingLaws :=
  @BettiMarkingLaws.of_prerequisites family proveBettiStiffGeometry proveArtinKit
    (@MetricVelocity.of_prerequisites proveArtinKit)

theorem maps : ConnectingMapLaws :=
  @ConnectingMapLaws.of_prerequisites proveArtinKit Harmony.holds

end JSP1045.MarkArtin
#print axioms JSP1045.MarkArtin.kit
#print axioms JSP1045.MarkArtin.family
#print axioms JSP1045.MarkArtin.laws
#print axioms JSP1045.MarkArtin.maps
