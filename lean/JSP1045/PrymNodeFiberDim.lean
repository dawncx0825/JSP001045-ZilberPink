import JSP1045.PrymStarFace
import JSP1045.PrymDivConnected

/-! Relative dimension of both base changes in the compact pencil. -/
noncomputable section
set_option maxHeartbeats 290000
namespace JSP1045.Prym.NodeOrbit.Star
open AlgebraicGeometry CategoryTheory SFT
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open HallTile
variable {K V : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    {M' : Moving (completed F.Z) (unmarked (completed F.Z)) N (Sp.pt F.a.J.a.toRingHom)}
    {G : Family (K := F.a.J) M'} {e : Pass V G.a.J} (A : Star G e)

theorem compact_pencil_dim (he : e.Principal) (dim : ∀ x, X.U.π.rdim x = 1) :
    ∀ x, (A.smoothing he).Z.bar.π.rdim x = 1 := by
  exact (A.smoothing he).bar_dim (face_dim (F := G) (compact_dim F.Z (face_dim (F := F) dim)))

end JSP1045.Prym.NodeOrbit.Star
#print axioms JSP1045.Prym.NodeOrbit.Star.compact_pencil_dim
