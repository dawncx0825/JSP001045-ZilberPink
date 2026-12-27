import JSP1045.ExpBound

/-! Bounding the torsion coset of a closure by logarithms on a dense constructible part. -/
noncomputable section
namespace JSP1045
open AlgebraicGeometry Set Module OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG

variable {G : AGp (Sp ℂ)} (d : G.SemiData)

theorem cosetDim_zcl (S : Set (Points d)) : cosetDim d (zcl S) = cosetDim d S := by
  apply le_antisymm
  · obtain ⟨T,hT,hs,e⟩ := cosetDim_attained d S
    exact (cosetDim_le d hT (zcl_minimal hs (coset_closed d hT))).trans_eq e
  · obtain ⟨T,hT,hs,e⟩ := cosetDim_attained d (zcl S)
    exact (cosetDim_le d hT (subset_zcl.trans hs)).trans_eq e

/-- The base point may lie outside the constructible part admitting logarithms.
Adjoining it leaves the closure unchanged and contributes the zero logarithm. -/
theorem cosetDim_le_dense_exp (H : AddSubgroup (Points d)) {Z U : Set (Points d)}
    (hi : ZI Z) (cz : ZC Z) (sub : U ⊆ Z) (ku : ZK U) (dense : zcl U = Z)
    (hc : ZC (H : Set (Points d))) (hk : @IsConnected _ (zar (Points d)) (H : Set (Points d)))
    {t w : Points d} (ht : ∃ n : ℕ, 0 < n ∧ n • t = 0) (hw : w ∈ Z)
    (ha : w ∈ (fun x => x + t) '' (H : Set (Points d)))
    (D : Submodule ℂ (LieG G)) (hh : ∀ x ∈ H, ∃ v ∈ D, expG d v = x)
    (hu : ∀ x ∈ U, ∃ v ∈ D, expG d v = x - w) :
    cosetDim d Z ≤ finrank ℂ D := by
  let S := insert w U
  have hs : zcl S = Z := Subset.antisymm (zcl_minimal (insert_subset hw sub) cz)
    (dense.symm.subset.trans (zcl_mono (subset_insert w U)))
  have is : ZI S := zi_zcl.mp (hs.symm ▸ hi)
  have ks : ZK S := by
    rw [show S = {w} ∪ U from singleton_union.symm]
    exact zk_singleton.union ku
  rw [← hs,cosetDim_zcl]
  refine (cosetDim_le_sum d H is hc hk ht (mem_insert w U) ha).trans ?_
  refine dim_le_exp d (sums_irreducible d H (connected_subgroup_zi d H hc hk)
    (is.image (translate_morph d _)) _) (sums_zk d H hc.zk (ks.image (translate_morph d _)) _) D
    (sums_in_exp d H D hh ?_ _)
  rintro _ ⟨x,hx,rfl⟩
  simp only [← sub_eq_add_neg]
  rcases mem_insert_iff.mp hx with rfl|hx
  · exact ⟨0,D.zero_mem,by rw [map_zero,sub_self]⟩
  · exact hu x hx

#print axioms cosetDim_le_dense_exp
end JSP1045
