import JSP1045.PinkGlue
import OAI.AlgebraicGeometry.ZilberPink.AG.SmoothPt

/-! A morphism with finite fibres out of a finite disjoint union of smooth models. -/
noncomputable section
namespace JSP1045.PinkBridge
open Set Topology _root_.AlgebraicGeometry
open OAI.AlgebraicGeometry.ZilberPink AG

theorem union_map {Y : Type} [Var Y] {I : Type} [Finite I]
    (X : I → Type) [∀ i, Var (X i)]
    (sm : ∀ i, Smooth (model (X i)).π) (qp : ∀ i, IsQuasiProjective (model (X i)).π)
    (p : ∀ i, X i → Y) (mp : ∀ i, Morph (p i))
    (fp : ∀ i y, (p i ⁻¹' {y}).Finite) :
    ∃ (Z : Type) (_ : Var Z) (j : ∀ i, X i → Z) (b : Z → Y),
      Smooth (model Z).π ∧ IsQuasiProjective (model Z).π ∧
      (∀ i, OpenImm (j i)) ∧ (∀ z : Z, ∃ i, z ∈ range (j i)) ∧ Morph b ∧
      (∀ y, (b ⁻¹' {y}).Finite) ∧ (∀ i, b ∘ j i = p i) ∧
      Pairwise (fun i k => Disjoint (range (j i)) (range (j k))) := by
  obtain ⟨Z,inst,j,_,qz,hj,cj,dj⟩ := finite_union X (fun i => normalVar_of_smooth (sm i)) qp
  have sz : Smooth (model Z).π := by
    apply AG.smooth_iff.mpr
    intro z
    obtain ⟨i,x,rfl⟩ := cj z
    exact (hj i).1.smoothPt_iff.mp (AG.smooth_iff.mp (sm i) x)
  have aux := cj
  choose a ha using aux
  choose r hr using (show ∀ z, ∃ x, j (a z) x = z from ha)
  let b : Z → Y := fun z => p (a z) (r z)
  have eq (i : I) (x : X i) : b (j i x) = p i x := by
    suffices ∀ k (y : X k), j k y = j i x → p k y = p i x from
      this _ _ (hr (j i x))
    intro k y e
    by_cases h : k = i
    · subst k
      exact congrArg (p i) ((hj i).1.imm.injective e)
    · exact (Set.disjoint_left.mp (dj h) ⟨y,e⟩ (mem_range_self x)).elim
  have mb : Morph b := Morph.of_cover (fun i => (hj i).1) cj
    (fun i => (mp i).congr fun x => (eq i x).symm)
  refine ⟨Z,inst,j,b,sz,qz,fun i => (hj i).1,cj,mb,?_,fun i => funext (eq i),dj⟩
  intro y
  refine (finite_iUnion (fun i => (fp i y).image (j i))).subset ?_
  intro z hz
  obtain ⟨i,x,rfl⟩ := cj z
  exact mem_iUnion.mpr ⟨i,x,(eq i x).symm.trans (mem_singleton_iff.mp hz),rfl⟩

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.union_map
