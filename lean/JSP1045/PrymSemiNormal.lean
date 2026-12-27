import JSP1045.PrymSemiProbe
import JSP1045.PrymClockAlong
import JSP1045.PrymArithmeticCut

/-! The semiabelian criterion now uses only normalized clocks. Growth
on all Cartesian changes is proved prior to testing arithmetic linkage. -/
noncomputable section
set_option maxHeartbeats 650000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Function Module SFT
open OAI.NumberTheory.Transcendence Groups Cell PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Coefficients FlagGeneration.CurveDetection
open HallTile BettiFrame BettiFrame.Family Central
attribute [local instance high] RemainingTests._proof_1
attribute [local instance] Tangent.Edge.current

def NormalComparison (N : ℕ) : Prop :=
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
      ∀ A : Y.Chosen D V, A.chart.ArithmeticCut (Y.ell.pull Y.leg) M (Y.g.comp Y.u)

theorem NormalComparison.generated {N : ℕ} (test : NormalComparison N) : GeneratedCurves := by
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
  have cut := test K Q z l m d M inj aff dim iz pc fr lat snd int bet gr Z Y k V mv ft gv wv minus
    src g wt Y₀.normalized Y₀.normal_calibration D node A
  have sp := Y.slide_span dim pc V minus A.chart.op A.chart.pt A.chart.slide
  exact (cut.limit gv (Y.along Y₀.normalized)).generated (Y.change.1.comp (DenseFinite.principal A.chart.op))
    (g.pull A.chart.a) wt sp

theorem semi_from_normal {N : ℕ} (live : Availability.Live)
    (test : NormalComparison N) : SemiabelianTarget :=
  semi_from_generated live test.generated

end JSP1045.Prym
#print axioms JSP1045.Prym.semi_from_normal
