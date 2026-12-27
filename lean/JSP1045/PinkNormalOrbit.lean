import JSP1045.PinkComponent
import JSP1045.PinkGlue
import JSP1045.PinkInvariant

/-! A normal quasi-projective model of a finite orbit space. -/
noncomputable section
namespace JSP1045.PinkBridge
open Set Topology OAI.AlgebraicGeometry.ZilberPink AG
open OAI.NumberTheory.Transcendence AlgebraicGeometry

variable {X Y : Type} [Var X] [Var Y] {G : Type} [Group G]

theorem finite_components (Y : Type) [Var Y] :
    (range (connectedComponent : Y → Set Y)).Finite := by
  let I := {s : Set Y | Comp univ s}
  have h : I.Finite := finite_comp univ
  choose a ha using (show ∀ s : I, (s.val : Set Y).Nonempty from
    fun s => (show Comp _ _ from s.property).zi.nonempty)
  have : Finite I := h
  refine (finite_range (fun s : I => connectedComponent (a s))).subset ?_
  rintro _ ⟨y,rfl⟩
  obtain ⟨s,hs,hy⟩ := exists_mem_comp (mem_univ y)
  have c := hs.zi.connected_of_zlc (hs.zlc zlc_univ)
  exact ⟨⟨s,hs⟩,(connectedComponent_eq (c.2.subset_connectedComponent hy (ha ⟨s,hs⟩))).symm⟩

theorem normalized_model {q : X → Y} (hn : NormalVar X) (qx : IsQuasiProjective (model X).π)
    (hq : ProperMorph q) (sur : Function.Surjective q) (tr : TransitiveFibres q)
    (qp : IsQuasiProjective (model Y).π) :
    ∃ (Z : Type) (_ : Var Z) (b : Z → Y), NormalVar Z ∧
      IsQuasiProjective (model Z).π ∧ Morph b ∧ IsHomeomorph b := by
  let I := ↥(range (connectedComponent : Y → Set Y))
  have : Finite I := finite_components Y
  let W (i : I) := i.val
  have dw : Pairwise (fun i k => Disjoint (W i) (W k)) := by
    rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ ne
    exact disjoint_left.mpr fun z hz hz' => ne (Subtype.ext
      ((connectedComponent_eq hz).trans (connectedComponent_eq hz').symm))
  have ow (i : I) : ZO (W i) := by
    obtain ⟨_,x,rfl⟩ := i
    exact zo_connectedComponent x
  have cw (y : Y) : ∃ i, y ∈ W i := ⟨⟨_,y,rfl⟩,mem_connectedComponent⟩
  have pieces (i : I) :
      ∃ (N : Type) (_ : Var N) (p : N → Y), NormalVar N ∧ IsQuasiProjective (model N).π ∧
        Morph p ∧ range p = W i ∧ IsEmbedding p := by
    obtain ⟨_,y,rfl⟩ := i
    exact normalize_piece hn qx hq sur tr qp y
  choose N inst p n m f r e using pieces
  exact glue_models W dw ow cw N n m p f r e

theorem normal_orbit (A : OrbitAction G X) (hn : NormalVar X) (qx : IsQuasiProjective (model X).π) :
    ∃ (Z : Type) (_ : Var Z) (g : X → Z), NormalVar Z ∧ IsQuasiProjective (model Z).π ∧
      ProperMorph g ∧ Function.Surjective g ∧ ∀ a b, g a = g b ↔ ∃ k, A.t k b = a := by
  obtain ⟨Y,v,q,qp,hq,sur,ker⟩ := algebraic_orbit A qx
  have iso (k : G) : IsoMorph (A.t k) :=
    IsoMorph.mk (A.alg k) (A.alg k⁻¹)
      (fun x => congrFun ((A.mul k k⁻¹).trans (show A.t (k*k⁻¹) = id by rw [mul_inv_cancel,A.one])) x)
      (fun x => congrFun ((A.mul k⁻¹ k).trans (show A.t (k⁻¹*k) = id by rw [inv_mul_cancel,A.one])) x)
  have tr : TransitiveFibres q := by
    intro a b e
    obtain ⟨k,h⟩ := (ker a b).mp e
    exact ⟨A.t k,iso k,funext fun x => (ker _ _).mpr ⟨k,rfl⟩,h⟩
  obtain ⟨Z,w,p,n,h,m,t⟩ := normalized_model hn qx hq sur tr qp
  let e := t.homeomorph p
  let g := e.symm ∘ q
  have eq (x : X) : p (g x) = q x := e.apply_symm_apply _
  have mg : Morph g := by
    apply (morph_iff_graph hn (e.symm.continuous.comp hq.morph.continuous)).mpr
    unfold ZKMap
    have r : range (fun x => (x,g x)) = {a : X × Z | q a.1 = p a.2} := by
      ext a
      constructor
      · rintro ⟨x,rfl⟩
        exact (eq x).symm
      · exact fun u => ⟨a.1,Prod.ext rfl (t.injective ((eq _).trans u))⟩
    rw [r]
    exact (zc_eq (hq.morph.comp morph_fst) (m.comp morph_snd)).zk
  refine ⟨Z,w,g,n,h,(properMorph_iff qx).mpr ⟨mg,?_⟩,e.symm.surjective.comp sur,
    fun a b => e.symm.injective.eq_iff.trans (ker a b)⟩
  exact isProperMap_of_comp_of_t2 mg.continuous m.continuous
    (show IsProperMap (p ∘ g) by rw [show p ∘ g = q from funext eq]; exact hq.isProperMap)

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.normal_orbit
