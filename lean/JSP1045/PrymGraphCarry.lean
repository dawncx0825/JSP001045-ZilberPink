import JSP1045.PrymBasicNarrow
import JSP1045.PrymDivClockEdge
import JSP1045.PrymRayGraph

/-! The reference ray on a pointed refinement has precisely the old
inertia and the pullback of the old arithmetic action. -/
noncomputable section
set_option maxHeartbeats 280000
namespace JSP1045.Prym.Graph
open Matrix OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent FlagGeneration.CurveDetection
open Lattice.Chart Bank Cusp
local notation "K" => ℚ_[2]
variable {S J T U : Hall} {n l : Type} [Fintype n] [DecidableEq n] [Fintype l] [DecidableEq l]
    {f : Pass T J} {g : Pass U T}

lemma based_comp (pf : f.Pointed) (pg : g.Pointed) (q : U.Anchor) :
    Ray.based (f.comp g) (pf.comp pg) q = Ray.based f pf (Ray.based g pg q) :=
  g.toHom.comp_send _ _ f.toHom _ _ q

lemma based_eq {a d : Pass U J} (pa : a.Pointed) (pd : d.Pointed)
    (e : a = d) (q : U.Anchor) : Ray.based a pa q = Ray.based d pd q := by
  subst d
  rfl

lemma tr_based (P : ArithmeticSystem 2 J l) (f : Pass T J) {s : J.Mark}
    (p : f.lift T.zero = s) (q : T.Anchor) :
    P.tr s s (Ray.based f p q) = (P.pull f).onAnchor q := by
  subst s
  rfl

variable [Current] {b : CurveInduction S} {o : Hom J b.Y.H} {z : o.ψ b.t = 0}
    {o' : Hom T b.Y.H} {z' : o'.ψ b.t = 0}
    (a : MarkedRay (H b) (basicEdge b o z) (J.loc J.zero).toRingHom)
    (pf : f.Pointed) (e : o' = o.comp f.toHom)

def carry (z' : o'.ψ b.t = 0) :=
  basicPull (b := b) z f e z' a ((f.loc_lift _).symm.trans (congrArg J.loc pf))

include pf e in
lemma carry_up (q : T.Anchor) :
    a.up a (Ray.based f pf q) = (carry a pf e z').up (carry a pf e z') q :=
  basicPush_up (b := b) z f e (carry a pf e z') (carry a pf e z')
    ((f.loc_lift _).symm.trans (congrArg J.loc pf)) ((f.loc_lift _).symm.trans (congrArg J.loc pf)) q

include pf e in
lemma carry_inertia : a.inertia = (carry a pf e z').inertia :=
  basicPush_inertia (b := b) z f e (carry a pf e z') ((f.loc_lift _).symm.trans (congrArg J.loc pf))

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.carry_up
#print axioms JSP1045.Prym.Graph.carry_inertia
