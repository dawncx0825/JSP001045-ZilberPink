import JSP1045.PrymOpenReturned
import JSP1045.PrymDivFactorPass

/-! Evaluate the outer scalar character on the section of the
inner family. Only the restriction of the map at time zero matters. -/
noncomputable section
set_option maxHeartbeats 200000
namespace JSP1045.Prym.NodeOrbit.Star
open AlgebraicGeometry CategoryTheory SFT Function Matrix
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection

variable [Current] {K T J V : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    {M' : Moving (completed F.Z) (unmarked (completed F.Z)) N (Sp.pt F.a.J.a.toRingHom)}
    {G : Family (K := F.a.J) M'} {e : Pass V G.a.J} (A : Star G e) (he : e.Principal)
    (g : Pass T A.S) (C : Factor V) (j : Pass J T)

theorem narrow_twist {s : T.Mark} (a : A.sourceRay he g s) (r : T.Route (T.loc s) (T.loc s)) :
    (C.pull A.toBase).tr (a.up a r) = (C.pull (A.p.comp g).toHom).tr r := by
  have eq : (A.originToBase.comp (A.narrow g)).ψ = (A.p.comp g).ψ := by
    rw [originToBase,narrow,Hom.comp_assoc,← Hom.comp_assoc A.C.x,A.retract]
    rfl
  exact Factor.edge_up (e := Bank.basicEdge A.C.toCurveInduction (A.narrow g)
    (A.narrow_zero he g)) (A.p.comp g).toHom A.toBase A.originToBase.ψ eq rfl C a a r

omit [Current] in
private lemma based_val {W U : Hall} (C' : Factor U) (f : Pass W U)
    {x : U.Mark} (h : f.lift W.zero = x) (q : W.Anchor) :
    C'.tr (Ray.based f h q) = (C'.pull f.toHom).tr q := by
  rw [Ray.based,Factor.send_val]

omit [Current] in
private lemma based_comp {U D : Hall} (P : Factor T) (u : Pass U J) (d : Pass D U)
    (pt : d.lift D.zero = U.zero) (r : D.Anchor) :
    P.tr (Ray.based ((j.comp u).comp d) (congrArg (j.comp u).lift pt) r) =
      ((P.pull j.toHom).pull u.toHom).tr (Ray.based d pt r) := by
  refine (based_val P ((j.comp u).comp d) (x := (j.comp u).lift U.zero)
    (congrArg (j.comp u).lift pt) r).trans (Eq.trans ?_
    (based_val ((P.pull j.toHom).pull u.toHom) d pt r).symm)
  rw [Factor.pull_comp,Factor.pull_comp]
  simp only [Pass.comp_toHom,Hom.comp_assoc]

theorem anchor_twist {U D : Hall} (u : Pass U J) (d : Pass D U) (pt : d.lift D.zero = U.zero)
    (a : A.sourceRay he g ((j.comp u).lift U.zero)) (r : D.Anchor) :
    (C.pull A.toBase).tr (a.up a
      (Ray.based ((j.comp u).comp d) (congrArg (j.comp u).lift pt) r)) =
      ((C.pull ((A.p.comp g).comp j).toHom).pull u.toHom).tr
        (Ray.based d pt r) := by
  rw [A.narrow_twist he g C a]
  have t := based_comp j (C.pull (A.p.comp g).toHom) u d pt r
  rw [Factor.pull_comp C (A.p.comp g).toHom j.toHom] at t
  exact t

end JSP1045.Prym.NodeOrbit.Star
#print axioms JSP1045.Prym.NodeOrbit.Star.anchor_twist
