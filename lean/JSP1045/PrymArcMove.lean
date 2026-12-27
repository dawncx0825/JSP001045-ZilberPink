import JSP1045.PrymArcTransportCut

/-! Multiplicativity of arc transports and invariance under independent
cuts at source and target. -/
noncomputable section
namespace JSP1045.Prym.Bank.Arc
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent
open Lattice.Chart
open scoped unitInterval
variable [Current] {S D : Hall} {b : CurveInduction S} {o : Hom D b.Y.H}
    {z : o.ψ b.t = 0} {x y t : D.Pt} (v : Arc b o z x) (w : Arc b o z y)
    {n : Type} [DecidableEq n] [Fintype n] (V : ArithmeticSystem 2 (H b) n)

lemma tr_trans (a : Arc b o z t) (p : D.Route x y) (q : D.Route y t) :
    V.tr _ _ (v.up a (p.trans q)) = V.tr _ _ (w.up a q) * V.tr _ _ (v.up w p) :=
  (congrArg (V.tr _ _) (v.up_trans w a p q)).trans (V.tr_trans _ _ _ _ _)

theorem tr_shorten (p : D.Route x y) (i j : I) (hi : 0 < i) (hj : 0 < j) :
    V.tr _ _ (v.up w p) = V.tr _ _ ((v.cut i hi).up (w.cut j hj) p) := by
  have a := (v.cut i hi).tr_trans v V w (.refl _) p
  have d := (v.cut i hi).tr_trans (w.cut j hj) V w p (.refl _)
  rw [Site.FPath.refl_trans,v.tr_cut,mul_one] at a
  rw [Site.FPath.trans_refl,w.tr_cut,one_mul] at d
  exact a.symm.trans d

end JSP1045.Prym.Bank.Arc
#print axioms JSP1045.Prym.Bank.Arc.tr_shorten
