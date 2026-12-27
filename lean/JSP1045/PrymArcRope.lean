import JSP1045.PrymArcArithmetic
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ClosingPaths

/-! Reduce arithmetic comparison at arbitrary pairs to local path
transport and the arithmetic representation on a single anchor. -/
noncomputable section
set_option maxHeartbeats 340000
namespace JSP1045.Prym.Bank
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent
open Lattice.Chart Filter _root_.Topology
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]
variable [Current] {S J : Hall} {b : CurveInduction S} {o : Hom J b.Y.H}
    {z : o.ψ b.t = 0} {n m : Type} [DecidableEq n] [Fintype n] [Fintype m]
    {V : Coeff (H b) n}
    (eq : ∀ s t e, V.P t = GeneralLinearGroup.map η (V.shift s t e) * V.P s)
    {A : J.Mark → Matrix m n ℂ} (R : ∀ s, ImageAt b (o.pt (J.loc s)) V (A s))
    (u : Arc b o z (J.loc J.zero))

def FollowsLocally (z : o.ψ b.t = 0) : Prop :=
  ∀ s : J.Mark, ∀ᶠ t in 𝓝 s, ∃ (p : Path s t) (a : Arc b o z (J.loc s)) (d : Arc b o z (J.loc t)),
    (R s).row a = (R t).row d ∧
      V.tr _ _ (a.up d (J.sail ((Path.Homotopic.Quotient.mk p).map J.loc))) = 1

variable (v : ∀ s, Arc b o z (J.loc s))

def carried (s : J.Mark) :=
  ((R s).row (v s)).map ρ * (V.tr _ _ (u.up (v s) (J.rope s))).val

include eq in
lemma carried_eq (s : J.Mark) (a : Arc b o z (J.loc s)) :
    carried R u v s = ((R s).row a).map ρ * (V.tr _ _ (u.up a (J.rope s))).val := by
  have t := u.tr_trans a V.toArithmeticSystem (v s) (J.rope s) (.refl _)
  rw [Site.FPath.trans_refl] at t
  rw [carried,t,Units.val_mul,← Matrix.mul_assoc,(R s).swap eq a (v s)]

include eq in
theorem rope_rows (v : ∀ t, Arc b o z (J.loc t)) (loc : FollowsLocally R z) (s : J.Mark) (a : Arc b o z (J.loc s)) :
    ((R s).row a).map ρ * (V.tr _ _ (u.up a (J.rope s))).val =
      ((R J.zero).row u).map ρ := by
  have k : IsLocallyConstant (carried R u v) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro i
    filter_upwards [loc i] with j hj
    obtain ⟨p,c,d,e,r⟩ := hj
    have t := u.tr_trans c V.toArithmeticSystem d (J.rope i)
      (J.sail ((Path.Homotopic.Quotient.mk p).map J.loc))
    rw [J.rope_sail,r,one_mul] at t
    rw [carried_eq eq R u v i c,carried_eq eq R u v j d,e,t]
  have h := k.apply_eq_of_preconnectedSpace s J.zero
  rw [carried_eq eq R u v s a,carried,J.rope_zero,(R J.zero).swap eq] at h
  exact h

end JSP1045.Prym.Bank
#print axioms JSP1045.Prym.Bank.rope_rows
