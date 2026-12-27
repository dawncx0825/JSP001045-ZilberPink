import JSP1045.PrymDivGammaMap
import JSP1045.PrymDivLocalPull
import OAI.NumberTheory.Transcendence.Geo.Analytic.PeriodIntegration
import OAI.NumberTheory.Transcendence.Cell.RelativePeriods
import JSP1045.PrymVanRemoval
import OAI.NumberTheory.Transcendence.Geo.An.ImageDensity

/-! Evaluate a Čech replacement on the complex fiber after an arbitrary
change of coefficient ring. The primitive is retained explicitly, so
that endpoint corrections can be evaluated on a second window. -/
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 70000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open OAI.NumberTheory.Transcendence Geo Cx Cell

theorem Patched.differential {T : Type} [TopologicalSpace T] {R : RingSh (TopSite T)}
    {Q : PrelogSh R} {D : DiffSh Q} {U V : Opens T}
    {u v : D.omega.Raw} {f : R.Raw} (a : Patched D U V u v f) :
    (D.cdga.cx.res (left U V)).f 1 (onPart D a.l.regular) -
      (D.cdga.cx.res (right U V)).f 1 (onPart D a.r.regular) =
        (D.cdga.cx.sectionCx (part (U ⊓ V))).d rfl (zeroPart D a.reg) := by
  apply D.cdga.cx.intoCochains_f_injective (part (U ⊓ V)) 1
  rw [← Cx.Hom.comm,← a.sub,map_sub,map_sub,Cx.Hom.comm,Cx.Hom.comm,a.l.eqn,a.r.eqn,
    map_sub,map_sub]
  have e : (D.cdga.cx.god.res (left U V)).f 1 ((D.cdga.cx.god.globalRes (part U)).f 1 a.z) =
      (D.cdga.cx.god.res (right U V)).f 1 ((D.cdga.cx.god.globalRes (part V)).f 1 a.z) := rfl
  rw [e,sub_sub_sub_cancel_right]
  rfl


section
variable {T : Type} [TopologicalSpace T] {S W : Site}
  {A : CxSh (TopSite T)} {B : CxSh S} {C : CxSh W} {U : Opens T}

def windowPiece (u : A.Arrow B) (h : ∀ x, u.base x ∈ U) :
    Sh.Piece u.base (part U) (Sh.const S Unit) :=
  Sh.Piece.chart ⟨fun x _ => ⟨h x⟩,fun _ _ _ => TopSite.over_good u.base U _⟩

theorem window_restrict {u : A.Arrow B} (v : B.Arrow C) {w : A.Arrow C}
    (e : v.comp u = w)
    (k : Sh.Piece u.base (part U) (Sh.const S Unit))
    (l : Sh.Piece w.base (part U) (Sh.const W Unit)) :
    (v.onSection (Sh.Piece.unit v.base (Sh.const W Unit))).comp (u.onSection k) =
        w.onSection l := by
  rw [← CxSh.Arrow.comp_onSection]
  exact CxSh.Arrow.onSection_congr e
    (fun x _ _ => Subsingleton.elim (α := PLift (w.base x ∈ U)) _ _)

theorem window_diff {U V : Opens T} {u : A.Arrow B} (v : B.Arrow C)
    {S' : Site} {B' : CxSh S'} {u' : A.Arrow B'} (v' : B'.Arrow C)
    {w : A.Arrow C} (e : v.comp u = w) (e' : v'.comp u' = w)
    (k : Sh.Piece u.base (part U) (Sh.const S Unit))
    (k' : Sh.Piece u'.base (part V) (Sh.const S' Unit))
    (l : Sh.Piece w.base (part (U ⊓ V)) (Sh.const W Unit))
    (p : (A.sectionCx (part U)).E 1) (q : (A.sectionCx (part V)).E 1)
    (g : (A.sectionCx (part (U ⊓ V))).E 0)
    (h : (A.res (left U V)).f 1 p - (A.res (right U V)).f 1 q =
      (A.sectionCx (part (U ⊓ V))).d rfl g) :
    (v.onSection (Sh.Piece.unit v.base (Sh.const W Unit))).f 1 ((u.onSection k).f 1 p) -
      (v'.onSection (Sh.Piece.unit v'.base (Sh.const W Unit))).f 1 ((u'.onSection k').f 1 q) =
      C.globalCx.d (show (0:ℤ)+1=1 from rfl) ((w.onSection l).f 0 g) := by
  have a := congrArg (fun f => Cx.Hom.f f 1 p) (window_restrict v e k (l.post (left U V)))
  have b := congrArg (fun f => Cx.Hom.f f 1 q) (window_restrict v' e' k' (l.post (right U V)))
  refine (congrArg₂ (· - ·) a b).trans ?_
  change (w.onSection l).f 1 ((A.res (left U V)).f 1 p) -
    (w.onSection l).f 1 ((A.res (right U V)).f 1 q) = _
  rw [← map_sub,h]
  exact ((w.onSection l).comm rfl g).symm

end

attribute [local irreducible] CxSh.god CxSh.sectionCx Cx.H Cx.Hom.H
  CxSh.Arrow.onSection CxSh.Arrow.rg CxSh.intoRsections
variable {R K : Type} [CommRing R] [CommRing K]
    {Y : SchFT R} {X D : SchFT K} (σ : R →+* K)
    {U V : Opens Y.X} {u v : (omega Y).Raw} {g : Y.X.Raw}
    (a : Patched (od Y) U V u v g)

def chartArrow (j : X ⟶ Y.baseChange (Sp.map σ)) :
    (od Y).cdga.cx.Arrow (od X).cdga.cx :=
  (((naiveSpaces K).map j).forms.cx).comp (((naiveSpacesBase σ).app Y).forms.cx)

def verticalArrow (j : D ⟶ X) : (od X).cdga.cx.Arrow (od D).cdga.cx :=
  ((naiveSpaces K).map j).forms.cx

theorem chart_comp (j : X ⟶ Y.baseChange (Sp.map σ)) (f : D ⟶ X) :
    (verticalArrow f).comp (chartArrow σ j) = chartArrow σ (f ≫ j) := by
  unfold chartArrow verticalArrow
  rw [Functor.map_comp,DiffSpace.forms_comp,CDGASh.Arrow.comp_cx]
  exact (CxSh.Arrow.comp_assoc ((naiveSpaces K).map f).forms.cx
    ((naiveSpaces K).map j).forms.cx ((naiveSpacesBase σ).app Y).forms.cx).symm

attribute [local irreducible] DiffSpace.derived DiffSpace.sections DiffSpace.into Geo.naive
  Cell.cohSingleIso comparisonIso
local notation "Bc" => Y.baseChange (Sp.map σ)
def Patched.zFiber : ((N K).obj (op (Bc))).E 1 :=
  ((Nbase σ).app (op Y)).f 1 ((comparisonIso Y).hom.f 1 a.z)

lemma Patched.cycleFiber : ((N K).obj (op (Bc))).Cycle (a.zFiber σ) :=
  (a.cycle.map (comparisonIso Y).hom).map ((Nbase σ).app (op Y))

lemma Patched.hnFiber :
    (Cell.Along.singleCart (Y.cart (Sp.map σ))).pullN 1 a.realizedN =
      singleN (Bc) (((N K).obj (op (Bc))).cl (a.zFiber σ)) := by
  apply (iso_qiso (cohSingleIso (N K) (Bc)) 1).1
  rw [singleN_eq,Cell.Along.pullN_apply]
  have e := Cell.Along.pull_single (Nbase σ) _ (Y.cart (Sp.map σ)).over
  rw [Cell.Along.pullObj_bc] at e
  rw [Cell.Along.singleCart,square_H_apply e,a.realizedN_eq]
  refine Eq.trans (congrArg (((Nbase σ).app (op Y)).H 1)
    (Cx.Hom.H_cl (comparisonIso Y).hom a.cycle)) ?_
  exact Cx.Hom.H_cl ((Nbase σ).app (op Y)) (a.cycle.map (comparisonIso Y).hom)

attribute [local semireducible] comparisonIso DiffSpace.derived DiffSpace.sections DiffSpace.into Geo.naive
set_option maxHeartbeats 135000
variable (j : X ⟶ Y.baseChange (Sp.map σ))
    (k : Sh.Piece (chartArrow σ j).base (part U) (Sh.const (TopSite X.X) Unit))

def readOne (h : (omega Y).RegOn U u) : ((NΓ K).obj (op X)).E 1 :=
  (ordinaryGamma X).hom.f 1 (((chartArrow σ j).onSection k).f 1 (onPart (od Y) h))

def readZero (h : Y.X.𝒪.RegOn U g) : ((NΓ K).obj (op X)).E 0 :=
  (ordinaryGamma X).hom.f 0 (((chartArrow σ j).onSection k).f 0 (zeroPart (od Y) h))

def readPrimitive (p : ((od Y).cdga.cx.cochains (part U)).E 0) :
    ((N K).obj (op X)).E 0 := (comparisonIso X).hom.f 0 (((chartArrow σ j).onCochains k).f 0 p)

theorem readOne_closed (h : (omega Y).RegOn U u)
    (low : ∀ x, Subsingleton (((od Y).stalk x).cdga.Piece 2)) :
    ((NΓ K).obj (op X)).Cycle (readOne σ j k h) :=
  ((cycle_part low h).map ((chartArrow σ j).onSection k)).map (ordinaryGamma X).hom

private lemma chart_stage {A B C D : Cx} (h : A = C) (g : B = D)
    (f : Cx.Hom A B) (v : Cx.Hom C D) (e : HEq f v)
    (i : A ≅ C) (j : B ≅ D) (hi : i = eqToIso h) (hj : j = eqToIso g)
    (x : A.E 1) : j.hom.f 1 (f.f 1 x) = v.f 1 (i.hom.f 1 x) := by
  subst i j C D
  cases e
  rfl

private lemma canonicalN_aux {A B : Cx} (h : A = B) :
    ∃ e : A = B, eqToIso h = eqToIso e := ⟨h,rfl⟩

private lemma canonicalN (X : SchFT K) :
    ∃ e : (od X).cdga.cx.Rsections = (N K).obj (op X), comparisonIso X = eqToIso e := by
  unfold comparisonIso
  apply canonicalN_aux

private lemma canonicalG (X : SchFT K) :
    ∃ e : (od X).cdga.cx.globalCx = (NΓ K).obj (op X), ordinaryGamma X = eqToIso e := by
  unfold ordinaryGamma
  apply canonicalN_aux

private lemma raw_vert (S : DiffSpace.SheafTheory) {A B : DiffSpace} (f : A ⟶ B) :
    HEq (S.data.map f).global (S.global.map f) := HEq.rfl

private lemma one_diff {A B : DiffSpace} (f : A ⟶ B) :
    HEq f.forms.cx.global (DiffSpace.sections.map f) := raw_vert DiffSpace.deRham f

attribute [local irreducible] DiffSpace.sections DiffSpace.derived
private theorem vertical_heq (f : D ⟶ X) :
    HEq (verticalArrow f).global ((NΓ K).map f.op) :=
  (one_diff ((naiveSpaces K).map f)).trans
    (heq_of_eq (DiffSpace.sections.eval_map (naiveSpaces K) f.op).symm)

theorem vertical_apply (f : D ⟶ X) (z : (od X).cdga.cx.globalCx.E 1) :
    (ordinaryGamma D).hom.f 1 ((verticalArrow f).global.f 1 z) =
      ((NΓ K).map f.op).f 1 ((ordinaryGamma X).hom.f 1 z) := by
  obtain ⟨e,he⟩ := canonicalG X
  obtain ⟨d,hd⟩ := canonicalG D
  exact chart_stage e d _ ((NΓ K).map f.op) (vertical_heq f) _ _ he hd z

attribute [local semireducible] DiffSpace.derived

private lemma raw_pair (S : DiffSpace.SheafTheory) {A B C : DiffSpace} (f : A ⟶ B) (g : B ⟶ C) :
    HEq ((S.data.map f).rg.comp (S.data.map g).rg)
      ((S.hyper.map f).comp (S.hyper.map g)) := HEq.rfl

private lemma two_diff {A B C : DiffSpace} (f : A ⟶ B) (g : B ⟶ C) :
    HEq (f.forms.cx.rg.comp g.forms.cx.rg)
      ((DiffSpace.derived.map f).comp (DiffSpace.derived.map g)) := raw_pair DiffSpace.deRham f g

attribute [local irreducible] DiffSpace.derived
private lemma chart_heq :
    HEq (chartArrow σ j).rg (((N K).map j.op).comp ((Nbase σ).app (op Y))) := by
  unfold chartArrow
  erw [CxSh.Arrow.rg_comp]
  refine (two_diff ((naiveSpaces K).map j) ((naiveSpacesBase σ).app Y)).trans (heq_of_eq ?_)
  exact congrArg₂ Cx.Hom.comp (DiffSpace.derived.eval_map (naiveSpaces K) j.op).symm
    (DiffSpace.derived.nat_app (naiveSpacesBase σ) (op Y)).symm

lemma chart_apply :
    (comparisonIso X).hom.f 1 ((chartArrow σ j).rg.f 1 a.z) =
      ((N K).map j.op).f 1 (a.zFiber σ) := by
  obtain ⟨e,he⟩ := canonicalN Y
  obtain ⟨d,hd⟩ := canonicalN X
  exact chart_stage e d (chartArrow σ j).rg
    (((N K).map j.op).comp ((Nbase σ).app (op Y))) (chart_heq σ j)
    _ _ he hd a.z

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.Patched.differential
#print axioms JSP1045.Prym.Graph.window_diff
#print axioms JSP1045.Prym.Graph.Patched.hnFiber
#print axioms JSP1045.Prym.Graph.chart_apply
end

