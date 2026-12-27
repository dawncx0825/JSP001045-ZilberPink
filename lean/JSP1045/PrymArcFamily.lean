import JSP1045.PrymArcColumn

/-! Geometric motion of marked rays preserves the arithmetic inertia
matrix when the tip moves continuously in the marking space. -/
noncomputable section
set_option maxHeartbeats 300000
namespace JSP1045.Prym.Bank
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent FlagGeneration.CurveDetection
open Lattice.Chart Filter _root_.Topology
open scoped unitInterval
variable [Current] {J U : Hall} {n : Type} [DecidableEq n] [Fintype n]
    (V : ArithmeticSystem 2 U n) {E : Edge J.A U.A}
    {s t : J.Mark} (p : Path s t) (q : I → U.Mark) (cq : Continuous q)
    (f : I → Tangent.Ray E.A) (h : E.Family f)
    (r : ∀ i, E.Runs (f i) (J.eval (p i)) (U.eval (q i)))

include cq h r in
theorem family_transport {a b : U.Mark} (qa : q 0 = a) (qb : q 1 = b)
    (v : E.Runs (f 0) (J.eval s) (U.eval a)) (w : E.Runs (f 1) (J.eval t) (U.eval b)) :
    V.tr _ _ (E.up v w (J.sail ((Path.Homotopic.Quotient.mk p).map J.loc))) = 1 := by
  let l : Path a b := ⟨⟨q,cq⟩,qa,qb⟩
  refine Eq.trans ?_ (V.tr_sail a b (.mk l))
  apply congrArg (V.tr a b)
  refine Eq.trans ?_ (sail_forget U (l.map U.loc.continuous))
  have e : J.sail ((Path.Homotopic.Quotient.mk p).map J.loc) =
      Tangent.sail ((p.map J.loc.continuous).map (forget J).continuous) :=
    (sail_forget J (p.map J.loc.continuous)).symm
  rw [e]
  exact E.up_sail _ _ _ _ f rfl rfl r h

include cq h r in
theorem family_inertia {a b : U.Mark} (qa : q 0 = a) (qb : q 1 = b)
    (v : E.Runs (f 0) (J.eval s) (U.eval a)) (w : E.Runs (f 1) (J.eval t) (U.eval b)) :
    V.tr _ _ (E.inertia v) = V.tr _ _ (E.inertia w) := by
  let d := J.sail ((Path.Homotopic.Quotient.mk p).map J.loc)
  have e := family_transport V p q cq f h r qa qb v w
  have h' : E.Family (fun i => (f i).turn 1) := ⟨h.cont,h.arg.add continuousOn_const⟩
  have e' := family_transport V p q cq _ h' (fun i => (r i).turn 1) qa qb (v.turn 1) (w.turn 1)
  have a₁ := E.up_trans v (v.turn 1) (w.turn 1) (.refl _) d
  have a₂ := E.up_trans v w (w.turn 1) d (.refl _)
  erw [Site.FPath.refl_trans] at a₁
  erw [Site.FPath.trans_refl] at a₂
  have u := congrArg (V.tr a b) (a₁.symm.trans a₂)
  unfold d at u
  erw [V.tr_trans _ a,V.tr_trans _ b,e',e,one_mul,mul_one] at u
  exact u

end JSP1045.Prym.Bank
#print axioms JSP1045.Prym.Bank.family_inertia
