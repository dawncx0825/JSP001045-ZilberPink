import JSP1045.PrymDivWindowBase

/-! A primitive is transported by a commuting square of cochain maps.
First take the ordinary restriction on the window. Only then change
both complexes to the complexes used for period comparison. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 260000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open OAI.NumberTheory.Transcendence Geo Cx Cell
attribute [local irreducible] CxSh.god CxSh.sectionCx Cx.H Cx.Hom.H
  CxSh.Arrow.onSection CxSh.Arrow.rg CxSh.intoRsections
  DiffSpace.derived DiffSpace.sections DiffSpace.into Geo.naive comparisonIso ordinaryGamma

def JoinedAtOne {A B : Cx} (f : A.Hom B) (x : A.E 1) (y : B.E 1) : Prop :=
  ∃ p : B.E 0, B.d (show (0:ℤ)+1=1 from rfl) p = f.f 1 x - y

theorem JoinedAtOne.move {A B C D : Cx} (f : A.Hom B) (g : C.Hom D)
    (p : A.Hom C) (q : B.Hom D) (square : q.comp f = g.comp p)
    (x : A.E 1) (y : B.E 1) (z : D.E 1) (e : q.f 1 y = z)
    (h : JoinedAtOne f x y) : JoinedAtOne g (p.f 1 x) z := by
  obtain ⟨a,b⟩ := h
  refine ⟨q.f 0 a,?_⟩
  rw [Cx.Hom.comm,b,map_sub,e]
  exact congrArg (· - z) (congrArg (fun r => Cx.Hom.f r 1 x) square)

private theorem local_stage {T : Type} [TopologicalSpace T] {A : RingSh (TopSite T)}
    {Q : PrelogSh A} {E : DiffSh Q} {U : Opens T} {m : E.omega.Raw}
    {z : E.cdga.cx.Rsections.E 1} (l : LocalLift E U m z)
    {S : Site} {B : CxSh S} (r : E.cdga.cx.Arrow B)
    (k : Sh.Piece r.base (part U) (Sh.const S Unit)) :
    JoinedAtOne B.intoRsections ((r.onSection k).f 1 (onPart E l.regular)) (r.rg.f 1 z) :=
  ⟨_,pull_local r k z l.p (onPart E l.regular) l.eqn⟩

variable {R K : Type} [CommRing R] [CommRing K] {Y : SchFT R} {X : SchFT K} (σ : R →+* K)
    {U U₁ V : Opens Y.X} {u u₁ v : (omega Y).Raw} {g : Y.X.Raw}
    (a : Patched (od Y) U₁ V u₁ v g) (j : X ⟶ Y.baseChange (Sp.map σ))
    (k : Sh.Piece (chartArrow σ j).base (part U) (Sh.const (TopSite X.X) Unit))

private theorem before_chart (l : LocalLift (od Y) U u a.z) :
    JoinedAtOne (od X).cdga.cx.intoRsections
      (((chartArrow σ j).onSection k).f 1 (onPart (od Y) l.regular))
      ((chartArrow σ j).rg.f 1 a.z) :=
  local_stage (E := od Y) (B := (od X).cdga.cx) l (chartArrow σ j) k

theorem window_exact (l : LocalLift (od Y) U u a.z) :
    JoinedAtOne ((Ninto K).app (op X)) (readOne σ j k l.regular)
      (((N K).map j.op).f 1 (a.zFiber σ)) :=
  @JoinedAtOne.move (od X).cdga.cx.globalCx (od X).cdga.cx.Rsections
    ((NΓ K).obj (op X)) ((N K).obj (op X))
    (od X).cdga.cx.intoRsections ((Ninto K).app (op X))
    (ordinaryGamma X).hom (comparisonIso X).hom (ordinaryGamma_square X)
    (((chartArrow σ j).onSection k).f 1 (onPart (od Y) l.regular))
    ((chartArrow σ j).rg.f 1 a.z) (((N K).map j.op).f 1 (a.zFiber σ))
    (chart_apply σ a j) (before_chart σ a j k l)
end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.window_exact
