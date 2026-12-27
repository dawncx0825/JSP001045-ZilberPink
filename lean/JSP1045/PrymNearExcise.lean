import JSP1045.PrymNearOutside

/-! Extension and injectivity may both be tested separately on the
pairwise disjoint components of the deleted region. -/
noncomputable section
namespace JSP1045.Prym.Near
open Set Function Filter Topology Metric
open OAI.NumberTheory.Transcendence Betti MumfordTate.M

variable {X : Type} [TopologicalSpace X] {s : Set X}
    {ι : Type} [Finite ι] {Z : ι → Type} [∀ i, TopologicalSpace (Z i)]
    (j : ∀ i, C(Z i,X)) (hj : ∀ i, IsOpenEmbedding (j i))
    (dj : Pairwise (fun i k => Disjoint (range (j i)) (range (j k))))
    (cover : ∀ z, z ∈ interior s ∨ ∃ i, z ∈ range (j i))

include hj dj cover

lemma zero_local {n : ℤ} (x : subH ℚ s n)
    (hx : ∀ i, subPull ℚ (j i) (mapsTo_preimage _ s) n x = 0) : x = 0 := by
  let k : C(Σ i, Z i,X) := ⟨fun z => j z.1 z.2,continuous_sigma fun i => (j i).continuous⟩
  have inj : Injective k := by
    rintro ⟨i,a⟩ ⟨l,b⟩ e
    have il : i = l := by
      by_contra ne
      exact disjoint_left.mp (dj ne) (mem_range_self a) ⟨b,e.symm⟩
    subst l
    exact congrArg (Sigma.mk i) ((hj i).injective e)
  have emb : IsOpenEmbedding k :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap k.continuous inj
      (isOpenMap_sigma.mpr (fun i => (hj i).isOpenMap))
  have cov (z) : z ∈ interior s ∨ z ∈ interior (range k) := by
    rw [emb.isOpen_range.interior_eq]
    exact (cover z).imp_right fun ⟨i,y,hy⟩ => ⟨⟨i,y⟩,hy⟩
  apply (subPull_bijective_interior ℚ k (mapsTo_preimage _ s) rfl emb.isEmbedding cov n).1
  rw [map_zero]
  exact detect_sigma x k hx

lemma extends_local (x : cohom ℚ s 1)
    (hx : ∀ i, pullH ℚ (subMap (j i) (mapsTo_preimage _ s)) 1 x ∈
      range (pullH ℚ (subVal (j i ⁻¹' s)) 1)) :
    x ∈ range (pullH ℚ (subVal s) 1) := by
  apply (exact_pullH_δH ℚ _ (show (1:ℤ)+1 = 2 from rfl) _).mp
  refine zero_local j hj dj cover (boundary s x) (fun i => ?_)
  rw [boundary_pull]
  exact (exact_pullH_δH ℚ _ _ _).mpr (hx i)

lemma injective_local
    (hz : ∀ i, Subsingleton (subH ℚ (j i ⁻¹' s) 1)) :
    Injective (pullH ℚ (subVal s) 1) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y,rfl⟩ := (exact_πH_pullH ℚ _ 1 _).mp hx
  rw [zero_local j hj dj cover y (fun i => (hz i).elim ..),map_zero]

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.extends_local
#print axioms JSP1045.Prym.Near.injective_local
