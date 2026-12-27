/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors), commit
25d68c071b4859f800ddbe07a3d51f37830104d2,
OAI/AlgebraicGeometry/ZilberPink/AG/Normalize.lean and AG/Birational.lean.
Work over the complex field and retain the generic lift to show invariance.
-/
import OAI.AlgebraicGeometry.ZilberPink.AG.Birational
import OAI.AlgebraicGeometry.ZilberPink.AG.Spaces
import OAI.AlgebraicGeometry.ZilberPink.AG.Proper
import OAI.NumberTheory.Transcendence.Geo.Scheme.Normalize
import OAI.NumberTheory.Transcendence.Modularity.LLC.SurfaceNormalization

noncomputable section
namespace JSP1045.PinkBridge
open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.AlgebraicGeometry.ZilberPink AG
open Scheme

private lemma generic_iff {X Y : Scheme.{0}} [IrreducibleSpace X] [IrreducibleSpace Y]
    (f : X ⟶ Y) : IsDominant f ↔ f (genericPoint X) = genericPoint Y := by
  rw [_root_.AlgebraicGeometry.isDominant_iff, DenseRange, dense_iff_closure_eq]
  have h := (genericPoint_spec X).image f.continuous
  rw [image_univ] at h
  rw [← h, ← (genericPoint_spec Y)]
  rw [← inseparable_iff_closure_eq, inseparable_iff_eq]

private lemma dominates {X Y Z : Scheme.{0}}
    [IrreducibleSpace X] [IrreducibleSpace Y] [IrreducibleSpace Z]
    (f : X ⟶ Y) (g : Y ⟶ Z) [LocallyQuasiFinite g] (h : IsDominant (f ≫ g)) :
    IsDominant f := by
  rw [generic_iff, Hom.comp_apply] at h
  rw [generic_iff]
  by_contra ne
  have lt : f (genericPoint X) < genericPoint Y := lt_iff_le_not_ge.mpr
    ⟨genericPoint_specializes _, fun h => ne ((genericPoint_specializes _).antisymm h).eq.symm⟩
  have := g.strictMono_of_locallyQuasiFinite lt
  rw [h] at this
  exact this.not_ge (genericPoint_specializes _)

/-- A lift chosen over the generic point is preserved by symmetries over Y. -/
private lemma lift_generic {X Y : Scheme.{0}} [_root_.AlgebraicGeometry.IsIntegral X]
    [IrreducibleSpace Y] (hn : Modularity.LLC.Surface.IsNormal X)
    (f : X ⟶ Y) [IsDominant f] :
    ∃ g, g ≫ (Y.ptRes (genericPoint Y)).hom.fromNormalization = f ∧
      ∀ t : X ⟶ X, IsDominant t → t ≫ f = f → t ≫ g = g := by
  let x := genericPoint X
  let y := genericPoint Y
  have e : f x = y := (generic_iff f).mp inferInstance
  let p := (Y.ptRes y).hom
  let d := (X.ptRes x).hom
  let u := Sp.map (f.mapRes' x y e)
  have fp : d ≫ f = u ≫ p := congrArg pt.hom (f.pt_ptRes' x y e)
  have llp := Modularity.LLC.Surface.generic_llp hn (X.ptRes x)
    (pt.support_ptRes x) (by rw [pt.evalOs'_ptRes]; exact res_surjective x)
  have sq : (u ≫ p.toNormalization) ≫ p.fromNormalization = d ≫ f := by
    rw [Category.assoc, Hom.toNormalization_fromNormalization, fp]
  obtain ⟨g,hg,over⟩ := llp.lift sq
  refine ⟨g,over,?_⟩
  intro t ht he
  have te : t x = x := (generic_iff t).mp ht
  let v := Sp.map (t.mapRes' x x te)
  have tt : d ≫ t = v ≫ d := congrArg pt.hom (t.pt_ptRes' x x te)
  have vu : v ≫ u = u := by
    apply (cancel_mono p).mp
    rw [Category.assoc, ← fp, ← Category.assoc, ← tt, Category.assoc, he]
  have : IsDominant d := by
    rw [_root_.AlgebraicGeometry.isDominant_iff]
    intro z
    apply (genericPoint_specializes z).mem_closed isClosed_closure
    apply subset_closure
    exact ⟨_,pt.support_ptRes x⟩
  refine ext_of_isDominant_of_isSeparated p.fromNormalization
    (by rw [Category.assoc, over, he]) d ?_
  change d ≫ g = u ≫ p.toNormalization at hg
  rw [← Category.assoc, tt, Category.assoc, hg, ← Category.assoc, vu]

/-- Normalize the image of a proper surjection. Every symmetry over the
original image preserves the resulting proper surjection to its normalization. -/
theorem normalize {X Y : Type} [Var X] [Var Y] {f : X → Y}
    (hn : NormalVar X) (hx : ZI (univ : Set X))
    (hf : ProperMorph f) (hs : Function.Surjective f) :
    ∃ (N : Type) (_ : Var N) (p : N → Y) (g : X → N),
      ZI (univ : Set N) ∧ NormalVar N ∧ MorphWith @IsFinite p ∧
      ProperMorph g ∧ Function.Surjective g ∧ p ∘ g = f ∧
      ∀ t : X → X, IsoMorph t → f ∘ t = f → g ∘ t = g := by
  have hy : ZI (univ : Set Y) := by
    simpa only [image_univ, hs.range_eq] using hx.image hf.morph
  have := zi_univ_iff.mp hx
  have := zi_univ_iff.mp hy
  have := isIntegral_of_irreducibleSpace_of_isReduced (model X).X
  have := hf.morph.isDominant_iff.mpr (by rw [hs.range_eq, zcl_univ])
  let y := genericPoint (model Y).X
  let p := ((model Y).X.ptRes y).hom
  have fin := p.finite_fromNormalization (model Y).π
    (((model Y).π.fpAt y).essFiniteType_res)
  have : IsSFT p.fromNormalization := ⟨⟩
  let B : SchFT ℂ := .mk _ (p.fromNormalization ≫ (model Y).π)
  have : _root_.AlgebraicGeometry.IsIntegral B.X :=
    inferInstanceAs (_root_.AlgebraicGeometry.IsIntegral p.normalization)
  let N := AG.Space B
  have zir : ZI (univ : Set N) := zi_univ_iff.mpr (inferInstanceAs (IrreducibleSpace B.X))
  have nor : NormalVar N := p.normal_normalization
  let a : model N ⟶ model Y := ⟨p.fromNormalization,rfl⟩
  obtain ⟨l,hl,stable⟩ := lift_generic hn hf.morph.arrow.hom
  let b : model X ⟶ model N := ⟨l, by
    rw [← a.over, ← Category.assoc, show l ≫ a.hom = _ from hl, hf.morph.arrow.over]⟩
  have eq : onPts a ∘ onPts b = f := by
    funext x
    rw [Function.comp_apply, ← onPts_comp, show b ≫ a = hf.morph.arrow from SFT.Hom.ext hl,
      hf.morph.onPts_arrow]
  have : IsProper (l ≫ p.fromNormalization) := by
    rw [show l ≫ p.fromNormalization = _ from hl]
    exact hf.prop
  have proper : ProperMorph (onPts b) :=
    ⟨b, rfl, IsProper.of_comp l p.fromNormalization⟩
  have dense : zcl (range (onPts b)) = univ := by
    rw [← (morph_onPts b).isDominant_iff, Morph.arrow_onPts]
    exact dominates l p.fromNormalization (by rw [show l ≫ p.fromNormalization = _ from hl]; infer_instance)
  have closed : ZC (range (onPts b)) := by
    rw [← image_univ]
    exact zc_univ.image_of_proper proper
  rw [closed.zcl_eq] at dense
  refine ⟨N,inferInstance,onPts a,onPts b,zir,nor,⟨a,rfl,fin⟩,proper,
    range_eq_univ.mp dense,eq,?_⟩
  intro t ht he
  have := ht.isIso
  have tc : ht.morph.arrow ≫ hf.morph.arrow = hf.morph.arrow := by
    apply onPts_injective
    funext x
    rw [onPts_comp, ht.morph.onPts_arrow, hf.morph.onPts_arrow]
    exact congrFun he x
  have tb : ht.morph.arrow ≫ b = b := SFT.Hom.ext
    (stable ht.morph.arrow.hom inferInstance (congrArg SFT.Hom.hom tc))
  funext x
  rw [Function.comp_apply, ← ht.morph.onPts_arrow, ← onPts_comp, tb]

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.normalize
