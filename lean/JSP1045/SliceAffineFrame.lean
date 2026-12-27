import JSP1045.MarkRealization
import JSP1045.AffineMarked


/-! Transfer the affine curve bound through a monomorphism on a
pointed principal chart. -/
noncomputable section
namespace JSP1045.HallTile
open AlgebraicGeometry CategoryTheory Function Module SFT
open OAI.NumberTheory.Transcendence Groups Cell PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink.Coefficients
open BettiFrame

variable {H K : Hall} {I : Type} [Finite I] {P : SNC H.A}
    {y : I → (SFT.base (Sp H.A) ⟶ P.U)} {n : Type} [Fintype n] [DecidableEq n]
    {m : Marking H n (Cell.pair (markMap y)) 1}
    {d : Basis n H.A ((Cell.pair (markMap y)).HN 1)} {V : Panel 2 H n}

def FiberPropagation : Prop :=
  ∀ (H : Hall) (P : SNC H.A), PathConnectedSpace (P.U.pt (H.seat (H.loc H.zero))) →
    ∀ t, PathConnectedSpace (P.U.pt (H.seat t))

set_option maxHeartbeats 720000 in
theorem affine_frame (prop : FiberPropagation) (aff : IsAffineHom P.U.π)
    (con : PathConnectedSpace (P.U.pt (H.seat (H.loc H.zero))))
    (frame : m.DefinesPeriodFrame d V) (snd : V.Sound) (bet : V.BettiIntegral)
    (i : I) : Moderate V.P := by
  let := inputComparison
  have := isAffine_of_isAffineHom P.U.π
  intro S _ _ _ x cx sx b hb
  exact PanelGrowth.affine_marked_moderate (X := P.U) (y := y) (W := V) (n := n) m d
    (fun s => frame.period s) snd bet (prop H P con) i x cx sx b hb

end JSP1045.HallTile
#print axioms JSP1045.HallTile.affine_frame
