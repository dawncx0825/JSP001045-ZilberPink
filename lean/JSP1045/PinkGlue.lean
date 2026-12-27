import JSP1045.PinkUnion
import OAI.AlgebraicGeometry.ZilberPink.AG.Cover

/-! Gluing normal quasi-projective models of a finite open partition. -/
noncomputable section
namespace JSP1045.PinkBridge
open Set Topology _root_.AlgebraicGeometry
open OAI.AlgebraicGeometry.ZilberPink AG

/-- Assemble the individual parametrizations. Openness and the partition
property already imply that all pieces are closed. -/
theorem glue_models {Y : Type} [Var Y] {I : Type} [Finite I]
    (W : I → Set Y) (dw : Pairwise (fun i k => Disjoint (W i) (W k)))
    (ow : ∀ i, ZO (W i)) (cw : ∀ y, ∃ i, y ∈ W i)
    (N : I → Type) [∀ i, Var (N i)] (hn : ∀ i, NormalVar (N i))
    (hq : ∀ i, IsQuasiProjective (model (N i)).π) (p : ∀ i, N i → Y)
    (hp : ∀ i, Morph (p i)) (rp : ∀ i, range (p i) = W i)
    (ep : ∀ i, IsEmbedding (p i)) :
    ∃ (Z : Type) (_ : Var Z) (b : Z → Y), NormalVar Z ∧
      IsQuasiProjective (model Z).π ∧ Morph b ∧ IsHomeomorph b := by
  obtain ⟨Z,inst,j,nor,qp,hj,cj,dj⟩ := finite_union N hn hq
  have aux := cj
  choose a ha using aux
  choose r hr using (show ∀ z, ∃ x, j (a z) x = z from ha)
  let b : Z → Y := fun z => p (a z) (r z)
  have eq (i : I) (x : N i) : b (j i x) = p i x := by
    suffices ∀ k (y : N k), j k y = j i x → p k y = p i x from
      this _ _ (hr (j i x))
    intro k y e
    by_cases h : k = i
    · subst k
      exact congrArg (p i) ((hj i).1.imm.injective e)
    · exact (Set.disjoint_left.mp (dj h) ⟨y,e⟩ (mem_range_self x)).elim
  have mb : Morph b := Morph.of_cover (fun i => (hj i).1) cj
    (fun i => (hp i).congr fun x => (eq i x).symm)
  refine ⟨Z,inst,b,nor,qp,mb,mb.continuous,?_,?_,?_⟩
  · intro s hs
    have img : b '' s = ⋃ i, p i '' (j i ⁻¹' s) := by
      ext y
      constructor
      · rintro ⟨z,hz,rfl⟩
        obtain ⟨i,x,rfl⟩ := cj z
        exact mem_iUnion.mpr ⟨i,x,hz,(eq i x).symm⟩
      · intro h
        obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp h
        exact ⟨j i x,hx,eq i x⟩
    rw [img]
    apply isOpen_iUnion
    intro i
    have op : IsOpenEmbedding (p i) := ⟨ep i, (rp i).symm ▸ (ow i).isOpen⟩
    exact op.isOpenMap _ (hs.preimage (hj i).1.morph.continuous)
  · intro z z' e
    obtain ⟨i,x,rfl⟩ := cj z
    obtain ⟨k,y,rfl⟩ := cj z'
    rw [eq,eq] at e
    by_cases h : i = k
    · subst k
      exact congrArg (j i) ((ep i).injective e)
    · have hd : Disjoint (W i) (W k) := dw h
      rw [← rp i,← rp k] at hd
      exact (Set.disjoint_left.mp hd ⟨x,e⟩ (mem_range_self y)).elim
  · intro y
    obtain ⟨i,hi⟩ := cw y
    rw [← rp i] at hi
    obtain ⟨x,rfl⟩ := hi
    exact ⟨j i x,eq i x⟩

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.glue_models
