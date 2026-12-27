import JSP1045.PrymSemiLimit
import JSP1045.PrymChosenProbe
import JSP1045.PrymLogCut
import JSP1045.PrymMovingRich

/-! Formulate the remaining arithmetic input after choosing a common
Betti probe, clearing the actual logarithmic de Rham frame and preserving
full vertical span on the changed chart. -/
noncomputable section
set_option maxHeartbeats 650000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Function Module SFT
open OAI.NumberTheory.Transcendence Groups Cell PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Coefficients FlagGeneration.CurveDetection
open HallTile BettiFrame BettiFrame.Family Central
attribute [local instance high] RemainingTests._proof_1
attribute [local instance] Tangent.Edge.current

def ProbeComparison (N : ℕ) : Prop :=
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
      ∀ D : Y.Split, MarkedSmoothing.NodeSystem Y.Z (glue (X := Y.Z.U) D Y.reg) (M.pull Y.g) →
      ∀ A : Y.Chosen D V, A.chart.Cut (Y.ell.pull Y.leg) M (Y.g.comp Y.u)

theorem ProbeComparison.generated {N : ℕ} (test : ProbeComparison N) : GeneratedCurves := by
  intro H X y ih ax dx iy cp
  obtain ⟨K,e,Q,z,a,l,m,d,M,de,et,cx,fr,lat,snd,int,bet,gr,inj,aff,dim,iz,pc⟩ :=
    choose_frame X y ih ax dx iy cp none
  refine ⟨K,e,Q,z,a,l,m,d,M,de,et,cx,fr,?_⟩
  obtain ⟨Z,Y,k,V,mv,ft,gv,wv,minus,src,g,wt,_⟩ := MarkedSmoothing.fitted_smoothing Q z inj dim pc N
  obtain ⟨D⟩ := Y.split_exists
  have node := Y.source D fr inj iz dim
  let A := Classical.choice (Y.choose_probe inj iz dim ft D V gv minus)
  have cut := test K Q z l m d M inj aff dim iz pc fr lat snd int bet gr Z Y k V mv ft gv wv minus
    src g wt D node A
  have sp := Y.slide_span dim pc V minus A.chart.op A.chart.pt A.chart.slide
  exact cut.limit.generated (Y.change.1.comp (DenseFinite.principal A.chart.op))
    (g.pull A.chart.a) wt sp

theorem semi_from_probe {N : ℕ} (live : Availability.Live)
    (test : ProbeComparison N) : SemiabelianTarget :=
  semi_from_generated live test.generated

end JSP1045.Prym
#print axioms JSP1045.Prym.semi_from_probe
