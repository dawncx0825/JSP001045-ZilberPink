import JSP1045.PinkAlgebraicOrbit
import JSP1045.PinkNormalize
import OAI.AlgebraicGeometry.ZilberPink.AG.SmoothPt
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers

noncomputable section
namespace JSP1045.PinkBridge
open Set Topology OAI.AlgebraicGeometry.ZilberPink AG
open OAI.NumberTheory.Transcendence AlgebraicGeometry
variable {X Y : Type} [Var X] [Var Y] {q : X → Y}

def TransitiveFibres (q : X → Y) : Prop :=
  ∀ a b, q a = q b → ∃ t : X → X, IsoMorph t ∧ q ∘ t = q ∧ t b = a

theorem TransitiveFibres.isOpenMap (tr : TransitiveFibres q) (hq : ProperMorph q)
    (sur : Function.Surjective q) : IsOpenMap q := by
  intro s hs
  have top := hq.isProperMap.isClosedMap.isQuotientMap hq.morph.continuous sur
  apply top.isCoinducing.isOpen_preimage.mp
  apply isOpen_iff_mem_nhds.mpr
  rintro b ⟨a,ha,eq⟩
  obtain ⟨t,ht,et,rfl⟩ := tr a b eq
  exact Filter.mem_of_superset ((hs.preimage ht.morph.continuous).mem_nhds ha)
    (fun u hu => ⟨t u,hu,congrFun et u⟩)

theorem normalize_irred (hn : NormalVar X) (hx : ZI (univ : Set X))
    (hq : ProperMorph q) (sur : Function.Surjective q) (tr : TransitiveFibres q)
    (qp : IsQuasiProjective (model Y).π) :
    ∃ (N : Type) (_ : Var N) (p : N → Y), NormalVar N ∧ IsQuasiProjective (model N).π ∧
      Morph p ∧ Function.Surjective p ∧ IsEmbedding p := by
  obtain ⟨N,v,p,g,_,nor,fin,_,sg,eq,stable⟩ := normalize hn hx hq sur
  have inj : Function.Injective p := by
    intro a b e
    obtain ⟨x,rfl⟩ := sg a
    obtain ⟨y,rfl⟩ := sg b
    obtain ⟨t,ht,et,h⟩ := tr x y (by rw [← eq]; exact e)
    rw [← h]
    exact congrFun (stable t ht et) y
  have : IsFinite fin.morph.arrow.hom := fin.prop
  have pp : ProperMorph p := ⟨fin.morph.arrow,fin.morph.onPts_arrow.symm,inferInstance⟩
  refine ⟨N,v,p,nor,?_,fin.morph,?_,(IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
    ⟨fin.morph.continuous,inj,pp.isProperMap.isClosedMap⟩).isEmbedding⟩
  · obtain ⟨L,h⟩ := IsQuasiProjective.exists_isAmple (model Y).π
    exact (h.pull_affine fin.morph.arrow.hom).isQuasiProjective _
  · intro y
    obtain ⟨x,rfl⟩ := sur y
    exact ⟨g x,congrFun eq x⟩

theorem normalize_piece (hn : NormalVar X) (qx : IsQuasiProjective (model X).π)
    (hq : ProperMorph q) (sur : Function.Surjective q) (tr : TransitiveFibres q)
    (qp : IsQuasiProjective (model Y).π) (y : Y) :
    ∃ (N : Type) (_ : Var N) (p : N → Y), NormalVar N ∧ IsQuasiProjective (model N).π ∧
      Morph p ∧ range p = connectedComponent y ∧ IsEmbedding p := by
  obtain ⟨x,rfl⟩ := sur y
  let C := connectedComponent x
  let W := connectedComponent (q x)
  have co := zo_connectedComponent x
  have cc := zc_connectedComponent x
  have cl : IsClopen (q '' C) :=
    ⟨hq.isProperMap.isClosedMap _ cc.isClosed,tr.isOpenMap hq sur _ co.isOpen⟩
  let f : C → W := fun a => ⟨q a.val,hq.morph.continuous.mapsTo_connectedComponent x a.property⟩
  have fs : Function.Surjective f := by
    intro b
    obtain ⟨a,ha,e⟩ := cl.connectedComponent_subset (mem_image_of_mem q mem_connectedComponent) b.property
    exact ⟨⟨a,ha⟩,Subtype.ext e⟩
  have mf : Morph f := morph_subtype_iff.mpr (hq.morph.comp morph_val)
  have pf : ProperMorph f := (properMorph_iff (imm_val.quasiProjective qx)).mpr
    ⟨mf,isProperMap_of_comp_of_t2 mf.continuous continuous_subtype_val
      (hq.isProperMap.comp cc.closedImm_val.properMorph.isProperMap)⟩
  have tf : TransitiveFibres f := by
    intro a b e
    obtain ⟨t,ht,et,tb⟩ := tr a.val b.val (congrArg Subtype.val e)
    have mt : MapsTo t C C := by
      have m := ht.morph.continuous.mapsTo_connectedComponent b.val
      rwa [← connectedComponent_eq b.property,tb,← connectedComponent_eq a.property] at m
    obtain ⟨r,hr,rt,tt⟩ := ht.exists_inverse
    have mr : MapsTo r C C := by
      have m := hr.morph.continuous.mapsTo_connectedComponent a.val
      have ra : r a.val = b.val := by rw [← tb,rt]
      rwa [← connectedComponent_eq a.property,ra,← connectedComponent_eq b.property] at m
    let u : C → C := fun z => ⟨t z.val,mt z.property⟩
    let v : C → C := fun z => ⟨r z.val,mr z.property⟩
    have mu : Morph u := morph_subtype_iff.mpr (ht.morph.comp morph_val)
    have mv : Morph v := morph_subtype_iff.mpr (hr.morph.comp morph_val)
    exact ⟨u,IsoMorph.mk mu mv (fun z => Subtype.ext (rt z.val))
      (fun z => Subtype.ext (tt z.val)),funext (fun z => Subtype.ext (congrFun et z.val)),Subtype.ext tb⟩
  have hi : ZI (univ : Set C) := by
    rw [← imm_val.zi_image_iff, image_univ, Subtype.range_val]
    exact zi_connectedComponent_of_domain (fun u => (hn u).1) x
  obtain ⟨N,v,p,n,h,m,s,i⟩ := normalize_irred (co.openImm_val.normalVar hn) hi pf fs tf
    (imm_val.quasiProjective qp)
  refine ⟨N,v,Subtype.val ∘ p,n,h,morph_val.comp m,?_,IsEmbedding.subtypeVal.comp i⟩
  rw [range_comp,s.range_eq,image_univ,Subtype.range_val]

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.normalize_piece
