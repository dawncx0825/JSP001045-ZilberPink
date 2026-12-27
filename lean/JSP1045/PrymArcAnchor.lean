import JSP1045.PrymArcRope

/-! An intertwiner at one anchor suffices for all arithmetic routes.
Close any route by paths lifted to the two marking spaces. -/
noncomputable section
set_option maxHeartbeats 270000
namespace JSP1045.Prym.Bank
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent
open Lattice.Chart Filter _root_.Topology
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]
variable [Current] {S J : Hall} {b : CurveInduction S} {o : Hom J b.Y.H}
    {z : o.ψ b.t = 0} {n m : Type} [DecidableEq n] [Fintype n] [Fintype m] [DecidableEq m]
    {V : Coeff (H b) n}
    {A : J.Mark → Matrix m n ℂ} (R : ∀ s, ImageAt b (o.pt (J.loc s)) V (A s))
    (u : Arc b o z (J.loc J.zero)) (Y : ArithmeticSystem 2 J m)

theorem arithmetic (eq : ∀ s t e, V.P t = GeneralLinearGroup.map η (V.shift s t e) * V.P s)
    (v : ∀ s, Arc b o z (J.loc s)) (loc : FollowsLocally R z)
    (anc : ∀ q : J.Anchor, (Y.tr _ _ q).val * ((R J.zero).row u).map ρ =
      ((R J.zero).row u).map ρ * (V.tr _ _ (u.up u q)).val)
    (s t : J.Mark) (a : Arc b o z (J.loc s)) (d : Arc b o z (J.loc t))
    (p : J.Route (J.loc s) (J.loc t)) :
    (Y.tr s t p).val * ((R s).row a).map ρ =
      ((R t).row d).map ρ * (V.tr _ _ (a.up d p)).val := by
  have e : (J.moor s t p).trans (J.rope t) = (J.rope s).trans p := by
    rw [Hall.moor,Site.FPath.trans_assoc,Site.FPath.symm_trans,Site.FPath.trans_refl]
  have k := u.tr_trans u V.toArithmeticSystem d (J.moor s t p) (J.rope t)
  rw [e,u.tr_trans a V.toArithmeticSystem] at k
  have l : Y.tr _ _ (J.moor s t p) = Y.tr s t p := Y.onAnchor_moor s t p
  have h := anc (J.moor s t p)
  rw [l] at h
  let M := V.tr _ _ (u.up a (J.rope s))
  have f := congrArg (fun B => B * M⁻¹.val) (show
      ((Y.tr s t p).val * ((R s).row a).map ρ) * M.val =
      (((R t).row d).map ρ * (V.tr _ _ (a.up d p)).val) * M.val from by
    unfold M
    rw [Matrix.mul_assoc,rope_rows eq R u v loc s a,h,Matrix.mul_assoc,← Units.val_mul,
      k,Units.val_mul,← Matrix.mul_assoc,rope_rows eq R u v loc t d])
  simpa only [Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one] using f

end JSP1045.Prym.Bank
#print axioms JSP1045.Prym.Bank.arithmetic
