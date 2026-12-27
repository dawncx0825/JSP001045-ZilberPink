import JSP1045.LieImage
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular
import OAI.AlgebraicGeometry.ZilberPink.AG.Generic

/-! Compact algebraic images and the real span of their periods. -/
noncomputable section
namespace JSP1045
open CategoryTheory AlgebraicGeometry Set Module OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
attribute [local instance] expTheory

/-- A compact image of a real vector group forces its periods to span:
a nonzero functional annihilating them would descend to a continuous
surjection from the image to the real line. -/
theorem span_ker_of_compact_range {V A : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [T2Space A]
    (f : V →+ A) (hc : Continuous f) (hk : IsCompact (range f)) :
    Submodule.span ℝ (f.ker : Set V) = ⊤ := by
  let := FiniteDimensional.proper ℝ V
  let g := f.rangeRestrict
  have : CompactSpace f.range := isCompact_iff_compactSpace.mp hk
  have cg : Continuous g := hc.subtype_mk _
  have surj : Function.Surjective g := by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  have quo := (g.isOpenMap_of_sigmaCompact surj cg).isQuotientMap cg surj
  by_contra h
  obtain ⟨l,hl,e⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
  have fac : Function.FactorsThrough l g := by
    intro v w hv
    have hh : v-w ∈ (f.ker : Set V) := by
      change f (v-w) = 0
      rw [map_sub,sub_eq_zero]
      exact congrArg Subtype.val hv
    rw [← sub_eq_zero, ← map_sub]
    exact LinearMap.mem_ker.mp (e (Submodule.subset_span hh))
  let r := Function.extend g l (fun _ => l 0)
  have hrg : r ∘ g = l := fac.extend_comp (fun _ => l 0)
  have cr : Continuous r := quo.continuous_iff.mpr (by
    rw [hrg]
    exact l.continuous_of_finiteDimensional)
  apply NoncompactSpace.noncompact_univ (X := ℝ)
  rw [← Set.range_eq_univ.mpr (LinearMap.surjective_of_ne_zero hl), ← hrg,
    Set.range_comp, Set.range_eq_univ.mpr surj, Set.image_univ]
  exact isCompact_range cr

/-- If a point of the closure were missing, its translate of the subgroup
would lie entirely in the smaller-dimensional boundary. -/
theorem constructible_subgroup_closed {X : Type} [AddCommGroup X] [Var X]
    (K : AddSubgroup X) (hk : ZK (K : Set X)) (tr : ∀ x : X, Morph (fun y : X => y+x)) :
    ZC (K : Set X) := by
  suffices zcl (K : Set X) = K by rw [← this]; exact zc_zcl
  apply Set.Subset.antisymm _ subset_zcl
  intro x hx
  by_contra hn
  have sub : (K : Set X) ⊆ (fun y => y + -x) '' (zcl (K : Set X) \ K) := by
    intro y hy
    refine ⟨x+y,⟨?_,?_⟩,by simp [add_comm x y]⟩
    · have sub' : (K : Set X) ⊆ (fun z => z+y) ⁻¹' zcl (K : Set X) :=
        fun _ hz => subset_zcl (K.add_mem hz hy)
      exact zcl_minimal sub' (zc_zcl.preimage (tr y)) hx
    · intro hxy
      exact hn (by simpa using K.sub_mem hxy hy)
  exact (dimZ_boundary_lt hk ⟨x,hx,hn⟩).not_ge
    ((dimZ_mono sub).trans (dimZ_image_le (tr (-x)) _))

variable {G : AGp (Sp ℂ)} (d : G.SemiData) (H : AddSubgroup (Points d))

theorem abelian_image_compact (hc : ZC (H : Set (Points d))) :
    IsCompact ((fun x : Points d => d.p.pt (Sp.pt (.id ℂ)) x) '' (H : Set (Points d))) := by
  let q := Sp.pt (.id ℂ)
  have := d.av.smooth
  have := Smooth.isReduced d.A.alg.π
  let : Var d.A.ratPt := inferInstanceAs (Var (AG.Space d.A.alg))
  have hm : Morph (fun x : Points d => d.p.pt q x) := by
    refine ⟨d.p.alg, funext fun x => ?_⟩
    exact (AGp.alg_pt d.p (G.rawEquiv q x)).symm
  let p : Points d →+ d.A.ratPt := d.p.pt q
  have hk : ZK (H.map p : Set d.A.ratPt) := hc.zk.image hm
  have hZ : ZC (H.map p : Set d.A.ratPt) := by
    apply constructible_subgroup_closed _ hk
    intro t
    refine ⟨d.A.ratTranslation t, funext fun x => ?_⟩
    change x + t = d.A.act d.A (d.A.ratTranslation t) (Sp.pt (.id ℂ)) x
    rw [AGp.act_ratTranslation, AGp.ratMap_id]
  have := d.av.compact q
  exact hZ.isClosed.isCompact

/-- Periods in a subspace span it over the reals when its exponential image is compact. -/
theorem span_lattice_in_space {A : AGp (Sp ℂ)} (q : (Sp ℂ).pt ℂ)
    (W : Submodule ℂ (A.Lie q)) (hk : IsCompact (A.exp q '' (W : Set (A.Lie q)))) :
    Submodule.span ℝ {v | v ∈ W ∧ v ∈ A.lattice q} = W.restrictScalars ℝ := by
  let f := (A.exp q).comp W.subtype.toAddMonoidHom
  have h : range f = A.exp q '' (W : Set (A.Lie q)) := by
    ext x
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨v,v.property,rfl⟩
    · rintro ⟨v,hv,rfl⟩
      exact ⟨⟨v,hv⟩,rfl⟩
  have full := span_ker_of_compact_range f
    ((AGp.continuous_exp A q).comp continuous_subtype_val) (h.symm ▸ hk)
  let i : W →ₗ[ℝ] A.Lie q := W.subtype.restrictScalars ℝ
  have eq : i '' (f.ker : Set W) = {v | v ∈ W ∧ v ∈ A.lattice q} := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨v.property,AGp.mem_lattice.mpr hv⟩
    · rintro ⟨hx,hl⟩
      exact ⟨⟨x,hx⟩,AGp.mem_lattice.mp hl,rfl⟩
  rw [← eq, ← Submodule.map_span, full, Submodule.map_top]
  exact Submodule.range_subtype (W.restrictScalars ℝ)

/-- For a connected subgroup written as the exponential of L, the image of L
in the abelian Lie algebra is generated over ℝ by its abelian periods. -/
theorem abelian_image_span (hc : ZC (H : Set (Points d))) (L : Submodule ℂ (LieG G))
    (hh : ∀ x ∈ H, ∃ v ∈ L, expG d v = x) (he : ∀ v ∈ L, expG d v ∈ H) :
    let q := Sp.pt (.id ℂ)
    let W := L.map (d.p.d q)
    Submodule.span ℝ {v | v ∈ W ∧ v ∈ d.A.lattice q} = W.restrictScalars ℝ := by
  intro q W
  apply span_lattice_in_space
  have h : d.A.exp q '' (W : Set (d.A.Lie q)) =
      (fun x : Points d => d.p.pt q x) '' (H : Set (Points d)) := by
    ext x
    constructor
    · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
      exact ⟨expG d v,he v hv,AGp.pt_exp d.p v⟩
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨v,hv,rfl⟩ := hh a ha
      exact ⟨d.p.d q v,⟨v,hv,rfl⟩,(AGp.pt_exp d.p v).symm⟩
  rw [h]
  exact abelian_image_compact d H hc

#print axioms abelian_image_span
end JSP1045
