import JSP1045.SliceBoxes
import JSP1045.SliceMeasured
import JSP1045.SliceSource
import JSP1045.MarkFrobGeometric
import JSP1045.MarkFrobChart
import JSP1045.FrameMotion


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

attribute [local instance] Tangent.Edge.current

set_option maxHeartbeats 500000 in
theorem slice_output [CurveCriterion] {L : Hall}
    {Q : SNC L.A} {z : Option (Fin 1) → (SFT.base (Sp L.A) ⟶ Q.U)} {n : ℕ}
    {m : Marking L (Fin n) (Q.U.markCell z) 1}
    {dR : Basis (Fin n) L.A ((Q.U.markCell z).HN 1)} {V : Panel 2 L (Fin n)}
    (hi : Complex.I ∈ L.E) (frame : m.DefinesPeriodFrame dR V)
    (data :
(V.Sound → PanelGrowth.SemiBound L (PanelGrowth.frameSize V.P)) ∧
    FrobWeight.GeometricTest Q ∧
    (V.Sound → ∀ (K : Hall) (u : Pass K L) (J : Hall) (f : Pass J K),
      u.Principal → f.ψ.Etale → f.ψ.Finite → Function.Surjective f.lift →
      ∃ (B : Hall) (e : Pass B J), DenseFinite e ∧ SliceAt (Q.U.markCell z) (u.comp (f.comp e)))) :
(V.Sound → PanelGrowth.Upper V.P) ∧
    (V.Sound → ∀ (K : Hall) (u : Pass K L) (C : GL (Fin n) ℚ) (D : GL (Fin n) K.A)
      (J : Hall) (f : Pass J K) (i : FI)
      (b : Box (n := FI.of (Fin n)) i ((panel (V.dual.pull u) C D).pull f)),
      u.Principal → f.ψ.Etale → f.ψ.Finite → Function.Surjective f.lift →
      b.X.Good → Measured b.X.V) :=
  ⟨fun hv => PanelGrowth.SemiBound.upper hv (data.1 hv),
    all_boxes hi frame data.2.1 data.2.2⟩

end JSP1045.HallTile
#print axioms JSP1045.HallTile.slice_output
