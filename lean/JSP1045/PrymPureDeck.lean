import JSP1045.PrymDivDeck
import JSP1045.SliceArrow

/-! The involution on the cohomology of the interior double cover
in a given Betti and de Rham frame. -/
noncomputable section
namespace JSP1045.Prym.InteriorCover
open OAI.NumberTheory.Transcendence
open AlgebraicGeometry CategoryTheory Module Cell
open Geo PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients
open JSP1045.BettiFrame.Family

variable {K J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}
    (P : InteriorCover W u C)

lemma flip_sq : P.flip ≫ P.flip = 𝟙 P.curve := by
  ext
  exact P.D.universal.deck_sq

lemma tau_sq (x : C.star.U.Pt) : (P.tau x).comp (P.tau x) = LinearMap.id := by
  rw [tau,← pullS_comp,← singleMap_comp,P.flip_sq,singleMap_id,pullS_id]

end JSP1045.Prym.InteriorCover
#print axioms JSP1045.Prym.InteriorCover.tau_sq
