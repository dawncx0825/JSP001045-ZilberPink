import JSP1045.SliceOutput
import JSP1045.SliceBoxes
import JSP1045.SliceMeasured
import JSP1045.SliceSource
import JSP1045.MarkFrobGeometric
import JSP1045.MarkFrobChart
import JSP1045.FrameMotion
import JSP1045.DiffRoute

/-! Reduce the semiabelian branch to geometric fiber tests, period
bounds and an auxiliary curve degeneration. -/
noncomputable section
namespace JSP1045.HallTile
open AlgebraicGeometry CategoryTheory Set Matrix Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open Cell Geo MumfordTate SFT PanelGauge
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
open OAI.AlgebraicGeometry.ZilberPink.Period
open OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration
open BettiFrame.Family

variable {H : Hall} {P : SNC H.A} {y : Option (Fin 1) → (SFT.base (Sp H.A) ⟶ P.U)}

open BettiFrame FlagGeneration CurveDetection

attribute [local instance high] RemainingTests._proof_1
attribute [local instance] Tangent.Edge.current
def SliceTests (P : SNC H.A) (y : Option (Fin 1) → (SFT.base (Sp H.A) ⟶ P.U)) : Prop :=
  ∀ (L : Hall) (g : Pass L H) (Q : SNC L.A)
    (z : Option (Fin 1) → (SFT.base (Sp L.A) ⟶ Q.U)) (a : Cart (Sp.map g.ψ) Q.U P.U)
    (n : ℕ) (m : Marking L (Fin n) (Q.U.markCell z) 1)
    (dR : Basis (Fin n) L.A ((Q.U.markCell z).HN 1)) (V : Panel 2 L (Fin n)),
    g.Principal → (∀ i, (Cart.base _).Comm a (z i) (y i)) →
    m.Lattice → m.DefinesPeriodFrame dR V → V.Integral → V.BettiIntegral →
    (V.Sound → PanelGrowth.SemiBound L (PanelGrowth.frameSize V.P)) ∧
    FrobWeight.GeometricTest Q ∧
    (V.Sound → ∀ (K : Hall) (u : Pass K L) (J : Hall) (f : Pass J K),
      u.Principal → f.ψ.Etale → f.ψ.Finite → Function.Surjective f.lift →
      ∃ (B : Hall) (e : Pass B J), DenseFinite e ∧ SliceAt (Q.U.markCell z) (u.comp (f.comp e)))

def SliceCriteria : Prop :=
  ∀ (J : Hall) (Q : SNC J.A) (y : Option (Fin 1) → (SFT.base (Sp J.A) ⟶ Q.U)),
    Complex.I ∈ J.E → Function.Injective J.a.toRingHom →
    ∀ (G : AGp (Sp ℂ)) (d : G.SemiData) (x : Points d),
      PresentsAt d Q y J.a x → SliceTests Q y


set_option maxHeartbeats 1000000 in
theorem SliceTests.reduce [cc : CurveCriterion] (h : SliceTests P y)
    (hi : Complex.I ∈ H.E) : RemainingTests P y :=
  fun L g Q z a n m dR V pg comm lat frame int bet =>
    @slice_output cc L Q z n m dR V (g.le hi) frame
      (@h L g Q z a n m dR V pg comm lat frame int bet)

end JSP1045.HallTile
#print axioms JSP1045.HallTile.SliceTests.reduce
