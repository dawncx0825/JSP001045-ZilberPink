import JSP1045.PrymArcFinal
import JSP1045.PrymDivFactor

/-! Allow one arithmetic scalar correction on the clock coefficient.
This changes none of the period, Betti or growth data. -/
noncomputable section
set_option maxHeartbeats 1100000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Function Module SFT
open OAI.NumberTheory.Transcendence Groups Cell PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Coefficients FlagGeneration.CurveDetection
open HallTile BettiFrame BettiFrame.Family Central
attribute [local instance high] RemainingTests._proof_1
attribute [local instance] Tangent.Edge.current

def TwistedComparison (N : ℕ) : Prop :=
  ∀ (K : Hall) (Q : SNC K.A) (z : Option (Fin 1) → (SFT.base (Sp K.A) ⟶ Q.U))
    (l : ℕ) (m : Marking K (Fin l) (Q.U.markCell z) 1)
    (d : Basis (Fin l) K.A ((Q.U.markCell z).HN 1)) (M : Panel 2 K (Fin l)),
    Injective K.a.toRingHom → IsAffineHom Q.U.π → (∀ t, Q.U.π.rdim t = 1) → Injective z →
    PathConnectedSpace (Q.U.pt (K.seat (K.loc K.zero))) →
    m.DefinesPeriodFrame d M → m.Lattice → M.Sound → M.Integral → M.BettiIntegral →
    Moderate M.P →
    ∀ (Z Y : MarkedSmoothing Q z N) (k : ℕ) (V : Coeff Y.C.star.U.H (Fin k)),
      Y.Moves → Y.C.Fitted → V.Good → V.w = 1 → MinusAction Y.C.star.U.H Y.cov.curve Y.cov.flip V.toArithmeticSystem →
      Z.Source Y V → (Y.coupled V).Good → (Y.coupled V).w = 0 →
      Cusp.Normalized Y.ell → Cusp.Calibrated Y.ell →
      ∀ D : Y.Split, MarkedSmoothing.NodeSystem Y.Z (glue (X := Y.Z.U) D Y.reg) (M.pull Y.g) →
      ∀ A : Y.Chosen D V, ∃ F : Factor Y.C.star.U.H,
        A.chart.AnchorCut (F.coeff (Y.ell.pull Y.leg)) M (Y.g.comp Y.u)

open Jacobi Lattice.Chart
theorem Factor.finish {H S : Hall} {α : Type} [Fintype α] {n l : Type}
    [DecidableEq n] [Fintype n] [DecidableEq l] [Fintype l]
    {B : FreeBase (hallChart S) α} {V : Coeff B.star.U.H n}
    {R : Model B.toCurveInduction V} (L : LogChange B V R)
    (W : Coeff B.star.U.H (Fin 2)) (F : Factor B.star.U.H) {M : Panel 2 H l}
    (v : Pass S H) (ga : V.Good) (gw : W.Good) (wt : (V.tensor W).plus.w = 0)
    (along : Along B.toCurveInduction W)
    (sp : FullVerticalSpan (L.C.x.comp L.C.star.loc) (((V.tensor W).plus.pull L.a).toArithmeticSystem))
    (df : DenseFinite (v.comp L.u)) (a : L.AnchorCut (F.coeff W) M v) : Generated M := by
  have gt := (ga.tensor (F.good gw)).plus
  have cut := LogChange.AnchorCut.arithmetic (L := L) (V := V) (W := F.coeff W) a gt
  exact (cut.limit ga along).generated df (gt.pull L.a) wt sp

theorem TwistedComparison.generated {N : ℕ} (test : TwistedComparison N) : GeneratedCurves := by
  intro H X y ih ax dx iy cp
  obtain ⟨K,e,Q,z,a,l,m,d,M,de,et,cx,fr,lat,snd,int,bet,gr,inj,aff,dim,iz,pc⟩ :=
    choose_frame X y ih ax dx iy cp none
  refine ⟨K,e,Q,z,a,l,m,d,M,de,et,cx,fr,?_⟩
  obtain ⟨Z,Y₀,k,V,mv,ft,gv,wv,minus,src,-,-,-⟩ := MarkedSmoothing.fitted_smoothing Q z inj dim pc N
  let Y := Y₀.normalClock
  obtain ⟨g,wt⟩ := Y.coupled_good V gv wv
  obtain ⟨D⟩ := Y.split_exists
  have node := Y.source D fr inj iz dim
  let A := Classical.choice (Y.choose_probe inj iz dim ft D V gv minus)
  obtain ⟨F,anchor⟩ := test K Q z l m d M inj aff dim iz pc fr lat snd int bet gr Z Y k V mv ft gv wv minus
    src g wt Y₀.normalized Y₀.normal_calibration D node A
  exact Factor.finish A.chart (Y.ell.pull Y.leg) F (Y.g.comp Y.u) gv (Y.spec.good.pull Y.leg)
    wt (Y.along Y₀.normalized) (Y.slide_span dim pc V minus A.chart.op A.chart.pt A.chart.slide)
    (Y.change.1.comp (DenseFinite.principal A.chart.op)) anchor

theorem semi_from_twisted {N : ℕ} (live : Availability.Live)
    (test : TwistedComparison N) : SemiabelianTarget :=
  semi_from_generated live (TwistedComparison.generated test)

end JSP1045.Prym
#print axioms JSP1045.Prym.semi_from_twisted
