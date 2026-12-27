import JSP1045.SliceLocalization
import OAI.NumberTheory.Transcendence.Geo.Deligne.Density

/-! One denominator works for the map and every marked section. -/
noncomputable section
namespace JSP1045.BettiFrame.Family.Generic
open AlgebraicGeometry CategoryTheory Filter
open OAI.NumberTheory.Transcendence Spread SFT
open scoped nonZeroDivisors
variable {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    {Y : SchFT R} {J : Type} [Finite J]

abbrev into (R : Type) [CommRing R] := algebraMap R (FractionRing R)
abbrev loc (i : Stage R) := algebraMap R (Localization.Away i.val)

set_option maxHeartbeats 950000 in
theorem denominator [Resolution] (y : J → (base (Sp R) ⟶ Y)) (fp : IsFP Y.π)
    (U : SchFT (FractionRing R)) [sm : Smooth U.π] [IsAffine U.X]
    (dim : ∀ t, U.π.rdim t = 1)
    (f : U ⟶ Y.baseChange (Sp.map (into R))) (x : J → (base (Sp (FractionRing R)) ⟶ U))
    (eq : ∀ j, x j ≫ f = (Cart.base (Sp.map (into R))).liftMap (Y.cart _) (y j)) :
    ∃ (i : Stage R) (P : SNC (Localization.Away i.val))
      (g : P.U ⟶ Y.baseChange (Sp.map (loc i)))
      (z : J → (base (Sp (Localization.Away i.val)) ⟶ P.U))
      (a : Cart (Sp.map (gen i)) U P.U)
      (r : Cart (Sp.map (gen i)) (Y.baseChange (Sp.map (into R))) (Y.baseChange (Sp.map (loc i)))),
      IsAffineHom P.U.π ∧ (∀ t, P.U.π.rdim t = 1) ∧
      a.Comm r f g ∧ (∀ j, (Cart.base _).Comm a (x j) (z j)) ∧
      (∀ j, z j ≫ g = (Cart.base (Sp.map (loc i))).liftMap (Y.cart _) (y j)) ∧
      r.hom ≫ (Y.cart (Sp.map (loc i))).hom = (Y.cart (Sp.map (into R))).hom := by
  obtain ⟨Q,hQ,-⟩ := SnPair.compactify_affine U
  have ufp : IsFP U.π := by constructor
  exact (tower_curve (S := tower R) proj (fun h => proj_comm h) y fp U ⟨Q,hQ⟩
    ufp sm (isAffineHom_of_isAffine U.π) dim f x eq).exists

end JSP1045.BettiFrame.Family.Generic
#print axioms JSP1045.BettiFrame.Family.Generic.denominator
