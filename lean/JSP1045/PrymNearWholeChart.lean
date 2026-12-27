import JSP1045.PrymNearVariable

/-! The whole double cover, with no choice of time section, has
simultaneous nodal charts over its free parameters. -/
noncomputable section
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Scheme Function
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Analytic
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Near

private lemma cross_iso (v : Unit ⊕ Unit → ℂ) :
    HolIsoAt (fun w => (w (.inl ()),w (.inr ()))) v := by
  refine ⟨(regAt_apply _).prodMk (regAt_apply _),fun w => Node.cross w.1 w.2,
    regAt_pi.mpr ?_,.of_forall (fun _ => funext ?_),.rfl⟩
  · rintro (_ | _)
    · exact regAt_fst
    · exact regAt_snd
  · rintro (⟨⟩|⟨⟩) <;> rfl

private lemma frame_chart {X S : Scheme.{0}} {d : X ⟶ X} {f : X ⟶ S}
    {t : X.Raw} {x : X.pt ℂ} (n : NodeFrame f d t x.support)
    (w : d ≫ f = f) (sq : d ≫ d = 𝟙 X) (fixed : d.pt x = x)
    {ι : Type} [Fintype ι] (b : S.pt ℂ → ι → ℂ) (hb : HolIsoAt b (f.pt x)) :
    Nonempty (RelativeChart f.pt (fun z => z.eval t) d.pt x) := by
  let e := fun z : X.pt ℂ => (z.eval n.a,z.eval n.b)
  have ch : f.Chart x.support (fun i => Node.cross n.a n.b i x.support) := by
    convert n.chart using 1
    funext j
    cases j <;> rfl
  have iso := ch.holIsoAt_pt (x := x) (Node.cross n.a n.b) (by
    rintro (_ | _)
    · exact n.ra
    · exact n.rb)
  have he : HolIsoAt (fun z => (f.pt z,e z)) x :=
    ((HolIsoAt.id (x := f.pt x)).prodMap (cross_iso _)).comp
      (f := fun z : X.pt ℂ => (f.pt z,fun i => z.eval (Node.cross n.a n.b i))) (x := x) iso
  refine relative_chart (A := fun z => z.eval n.c) b hb he
    (Prod.ext ((x.eval_eq_zero_iff n.a).mpr n.na) ((x.eval_eq_zero_iff n.b).mpr n.nb))
    (pt.regAt_eval n.rc) ((x.eval_ne_zero_iff n.c).mpr n.uc)
    d.continuous_pt ?_ fixed ?_
  · intro z
    rw [← pt.pt_comp,sq,pt.pt_id]
  · intro z
    simp [e,← map_mul,n.eqn,pt.eval_pt,n.da,n.db,n.dc,← pt.pt_comp,w]

namespace WholeCover
variable {K J : Hall} {X : Scheme.{0}} {π : X ⟶ Sp K.A}
    {L : X.Line} {s h : X.Raw} {W : BranchSystem L s h π} {u : Pass J K}
    {C : FreeBase (hallChart J) W.ι} (F : WholeCover W u C)

def nodalPoint (x : F.curve.X.pt ℂ) := ¬ IsUnit (F.q.rawMap s (F.D.p x.support))

lemma node_time {x : F.curve.X.pt ℂ} (hx : Near.time C (F.curve.π.pt x) = 0) :
    C.t ∈ (F.curve.π x.support).asIdeal := by
  by_contra ht
  exact ((F.curve.π.pt x).eval_ne_zero_iff _).mpr ((Sp.raw_unit_iff _ _).mpr ht) hx

lemma fixed_node {x : F.curve.X.pt ℂ} (hx : Near.time C (F.curve.π.pt x) = 0)
    (hs : F.nodalPoint x) : F.flip.hom.pt x = x := by
  have ny := mt (F.D.universal.toRoot.unit_iff x.support).mp
    (Quad.quad_sing (v := F.param _) (h := F.q.rawMap h _) (F.time_zero (F.node_time hx)) hs)
  have hy := (x.eval_eq_zero_iff F.D.y).mpr ny
  have q := F.D.universal.pt_deck x
  apply F.D.universal.pt_ext _ _ q.1
  exact q.2.trans ((congrArg Neg.neg hy).trans ((neg_zero : -(0 : ℂ) = 0).trans hy.symm))

theorem whole_chart [Smooth π] (hd : ∀ x, π.rdim x = 1)
    {x : F.curve.X.pt ℂ} (hx : Near.time C (F.curve.π.pt x) = 0)
    (hs : F.nodalPoint x) :
    Nonempty (RelativeChart (C.forget.pt ∘ F.curve.π.pt) (Near.time C ∘ F.curve.π.pt)
      F.flip.hom.pt x) := by
  let := Fintype.ofFinite C.ι
  obtain ⟨n⟩ := F.frame hd (F.node_time hx) hs
  have e : Near.time C ∘ F.curve.π.pt = fun z => z.eval (F.curve.π.spCoord C.t) :=
    funext fun z => pt.eval_pt F.curve.π z (Sp.raw C.t)
  rw [e]
  exact frame_chart n F.flip_over F.D.universal.deck_sq (F.fixed_node hx hs) (axial C) (axis_chart C _)

end WholeCover
end JSP1045.Prym
#print axioms JSP1045.Prym.WholeCover.whole_chart
