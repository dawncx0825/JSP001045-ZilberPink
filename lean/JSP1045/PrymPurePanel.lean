import JSP1045.PrymPureFinal
/-! Construction of the H¹-panel and its integral anti-invariant
subpanel on the given punctured chart, assuming de Rham freeness. -/
noncomputable section
namespace JSP1045.Prym
open OAI.NumberTheory.Transcendence
open AlgebraicGeometry CategoryTheory Module Cell
open Geo PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients
open JSP1045.BettiFrame JSP1045.BettiFrame.Family

set_option maxHeartbeats 32000

namespace InteriorCover
variable {K J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}
    (P : InteriorCover W u C)

theorem pure_panel [IsProjective X.π] (h : Pure.FreePanels C.star.U.H P.curve P.flip) :
    PurePanel C.star.U.H P.curve P.flip := by
  have : Smooth P.curve.π := P.smooth
  have := P.proj_curve
  let := Fintype.ofFinite C.ι
  exact pure_of_free (H := C.star.U.H) P.curve P.flip h
    (etched (J := J) (K := K) (X := X) (W := W) (C := C)) P.flip_sq

end InteriorCover
end JSP1045.Prym
#print axioms JSP1045.Prym.InteriorCover.pure_panel
