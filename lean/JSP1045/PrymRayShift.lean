import JSP1045.PrymBankRay

/-! A route sent to two pairs of compatible markings differs precisely
by the two rational changes of marking. -/
noncomputable section
namespace JSP1045.Prym
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent
open Site.FPath
local notation "ρ" => algebraMap ℚ ℚ_[2]
variable {W : Type} [CommRing W] {x y : W →+* ℂ} {H : Hall} (π : H.A →+* W) (p : Route x y)

private lemma send_square {a b c d : H.Pt}
    (i : x.comp π = a.toRingHom) (j : y.comp π = b.toRingHom)
    (k : x.comp π = c.toRingHom) (l : y.comp π = d.toRingHom)
    (e : a = c) (f : b = d) :
    (H.dock e).trans (send π k l p) = (send π i j p).trans (H.dock f) := by
  subst c d
  erw [H.dock_rfl,H.dock_rfl,refl_trans]

theorem send_shift {n : Type} [DecidableEq n] [Fintype n]
    (V : ArithmeticSystem 2 H n) {a b c d : H.Mark}
    (i : x.comp π = H.eval a) (j : y.comp π = H.eval b)
    (k : x.comp π = H.eval c) (l : y.comp π = H.eval d)
    (e : H.loc a = H.loc c) (f : H.loc b = H.loc d)
    (h : V.tr c d (send π k l p) = 1) :
    V.tr a b (send π i j p) = GeneralLinearGroup.map ρ ((V.shift b d f)⁻¹ * V.shift a c e) := by
  have t := congrArg (V.tr a d) (send_square π p i j k l e f)
  erw [V.tr_trans (t := c),V.tr_trans (t := b),V.tr_dock,V.tr_dock,h,one_mul] at t
  rw [map_mul,map_inv,t,inv_mul_cancel_left]

end JSP1045.Prym
#print axioms JSP1045.Prym.send_shift
