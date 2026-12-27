import JSP1045.SliceTransfer
import JSP1045.SliceAffineFrame
import JSP1045.MarkArtin
import JSP1045.MarkIntegral
import JSP1045.AffineMarked
import JSP1045.SlicePull
import JSP1045.PrymModerate

/-! Transfer the affine curve bound through a monomorphism on a
pointed principal chart. -/
noncomputable section
namespace JSP1045.HallTile
open AlgebraicGeometry CategoryTheory Function Module SFT
open OAI.NumberTheory.Transcendence Groups Cell PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink.Coefficients
open BettiFrame BettiFrame.Family

variable {H K : Hall} {I : Type} [Finite I] {P : SNC H.A}
    {y : I → (SFT.base (Sp H.A) ⟶ P.U)} {n : Type} [Fintype n] [DecidableEq n]
    {m : Marking H n (P.U.markCell y) 1}
    {d : Basis n H.A ((P.U.markCell y).HN 1)} {V : Panel 2 H n}

set_option maxHeartbeats 650000 in
theorem growth_pulled (prop : FiberPropagation) (frame : m.DefinesPeriodFrame d V)
    (e : Pass K H) (R : SNC K.A) (w : I → (SFT.base (Sp K.A) ⟶ R.U))
    (T : SchFT K.A) (c : Cart (Sp.map e.ψ) T P.U) (b : R.U ⟶ T)
    (comm : ∀ j, (Cart.base _).Comm c (w j ≫ b) (y j))
    (aff : IsAffineHom R.U.π) (fib : SliceFiber (K.seat (K.loc K.zero)) b)
    {l : Type} [Fintype l] [DecidableEq l]
    {k : Marking K l (R.U.markCell w) 1}
    {d' : Basis l K.A ((R.U.markCell w).HN 1)} {M : Panel 2 K l}
    (fr : k.DefinesPeriodFrame d' M) (snd : M.Sound) (bet : M.BettiIntegral)
    (i : I) : Moderate (V.pull e).P := by
  let := inputMixed
  let := inputLog
  let := MarkArtin.laws
  let := MarkArtin.maps
  let := @MetricVelocity.of_prerequisites MarkArtin.kit
  have pc := fib.1
  have gr : Moderate M.P := affine_frame (H := K) (P := R) (I := I) (n := l) (y := w) (m := k) (d := d') (V := M) prop aff pc fr snd bet i
  obtain ⟨j,hj⟩ := markMap_square_cart _ c comm
  obtain ⟨q,mono⟩ := slice_after_pull (compatible P y) frame fr e
    (Along.isCart_pairCart hj) b (fun _ => rfl) K.zero fib.2
  intro S _ _ _ x cx sx b hb
  exact Prym.moderate_sub q mono gr x cx sx b hb

end JSP1045.HallTile
#print axioms JSP1045.HallTile.growth_pulled
