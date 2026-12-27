import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoPL

/-! Cohomology relative to an arbitrary closed or nonclosed fiber
can be detected separately on a finite disjoint family of charts. -/
noncomputable section
namespace JSP1045.Prym.Near
open Set Function Filter Topology
open OAI.NumberTheory.Transcendence Betti MumfordTate.M
open scoped unitInterval

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {s : Set X} {n : ℤ}

private lemma lift_clopen (j : C(Y,X)) (hj : IsOpenEmbedding j)
    (cl : IsClosed (range j)) (x : subH ℚ s n)
    (hx : subPull ℚ j (mapsTo_preimage _ s) n x = 0) :
    x ∈ range (subForget ℚ (show s ⊆ s ∪ range j from subset_union_left) n) := by
  let u := s ∪ range j
  let k : C(Y,u) := ⟨_,j.continuous.subtype_mk (fun y => Or.inr (mem_range_self y))⟩
  have e : IsEmbedding k := (IsEmbedding.of_comp_iff .subtypeVal).mp hj.isEmbedding
  have cov (y : u) : y ∈ interior (Support.part u s) ∨ y ∈ interior (range k) := by
    by_cases h : y.val ∈ range j
    · right
      have sub : subVal u ⁻¹' range j ⊆ range k := by
        rintro z ⟨a,hz⟩
        exact ⟨a,Subtype.ext hz⟩
      exact interior_mono sub (by rw [(hj.isOpen_range.preimage (subVal u).continuous).interior_eq]; exact h)
    · left
      have sub : subVal u ⁻¹' (range j)ᶜ ⊆ Support.part u s :=
        fun z hz => z.prop.resolve_right hz
      exact interior_mono sub (by rw [(cl.isOpen_compl.preimage (subVal u).continuous).interior_eq]; exact h)
  apply (exact_subForget_subPull ℚ _ _ x).mp
  apply (subPull_bijective_interior ℚ k (mapsTo_preimage _ (Support.part u s)) rfl e cov n).1
  rw [map_zero,subPull_comp_apply]
  exact hx

variable {ι : Type} {Z : ι → Type} [∀ i, TopologicalSpace (Z i)]

lemma detect_clopen (j : ∀ i, C(Z i,X)) (hj : ∀ i, IsOpenEmbedding (j i))
    (cl : ∀ i, IsClosed (range (j i)))
    (dj : Pairwise (fun i k => Disjoint (range (j i)) (range (j k))))
    (L : Set ι) (fin : L.Finite) (cover : ∀ y, y ∈ s ∨ ∃ i ∈ L, y ∈ range (j i))
    (x : subH ℚ s n) (hx : ∀ i ∈ L, subPull ℚ (j i) (mapsTo_preimage _ s) n x = 0) :
    x = 0 := by
  induction L, fin using Set.Finite.induction_on generalizing s with
  | empty =>
    have e : s = univ := eq_univ_of_forall fun y => (cover y).resolve_right (by simp)
    subst s
    exact (subH_univ_subsingleton ℚ n).elim .. 
  | @insert i L hi _ ih =>
    obtain ⟨y,rfl⟩ := lift_clopen (j i) (hj i) (cl i) x (hx i (mem_insert ..))
    suffices y = 0 by rw [this,map_zero]
    apply ih
    · intro z
      rcases cover z with hz|⟨k,hk,hz⟩
      · exact .inl (.inl hz)
      rcases hk with rfl|hk
      · exact .inl (.inr hz)
      · exact .inr ⟨_,hk,hz⟩
    intro k hk
    have e : j k ⁻¹' (s ∪ range (j i)) = j k ⁻¹' s := by
      ext z
      exact ⟨fun hz => Or.resolve_right hz (Set.disjoint_left.mp
        (dj (show k ≠ i from fun h => hi (h ▸ hk))) (mem_range_self z)),Or.inl⟩
    have h := hx k (mem_insert_of_mem _ hk)
    rw [subPull_subForget] at h
    have m : MapsTo (ContinuousMap.id (Z k)) (j k ⁻¹' s) (j k ⁻¹' (s ∪ range (j i))) :=
      fun _ hz => Or.inl hz
    apply (subPull_bijective_interior ℚ (.id (Z k)) m e .id (by simp) n).1
    rw [map_zero,subPull_comp_apply]
    exact h

variable [Finite ι]

lemma detect_sigma (x : subH ℚ s n) (j : C(Σ i, Z i,X))
    (hx : ∀ i, subPull ℚ (j.comp ⟨Sigma.mk i,continuous_sigmaMk⟩) (mapsTo_preimage _ s) n x = 0) :
    subPull ℚ j (mapsTo_preimage _ s) n x = 0 := by
  refine detect_clopen (Z := Z) (fun i => ⟨Sigma.mk i,continuous_sigmaMk⟩)
    (fun _ => .sigmaMk) (fun _ => IsClosedEmbedding.sigmaMk.isClosed_range) ?_
    univ finite_univ (fun y => .inr ⟨y.1,trivial,y.2,rfl⟩) _ ?_
  · intro i k h
    rw [Set.disjoint_left]
    rintro _ ⟨a,rfl⟩ ⟨b,e⟩
    exact h (congrArg Sigma.fst e.symm)
  · intro i _
    rw [subPull_comp_apply]
    exact hx i

lemma detect_many [T2Space X] (p : C(X,ℂ)) (hp : IsProperMap p)
    (j : ∀ i, C(Z i,X)) (hj : ∀ i, IsOpenEmbedding (j i))
    (dj : Pairwise (fun i k => Disjoint (range (j i)) (range (j k))))
    (move : ∀ x, p x = 0 → (∀ i, x ∉ range (j i)) → CanMove p ∅ x) :
    ∃ D ∈ 𝓝 (0 : ℂ), ∀ y ∈ D, ∀ (n : ℤ) (c : subH ℚ (p ⁻¹' {y}) n),
      (∀ i, subPull ℚ (j i) (mapsTo_preimage _ (p ⁻¹' {y})) n c = 0) →
      Support.res ℚ (p ⁻¹' D) (p ⁻¹' {y}) n c = 0 := by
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
  obtain ⟨D,hd,h⟩ := Plane.detection p hp 0 k emb (fun x hx ne =>
    move x hx fun i ⟨z,hz⟩ => ne ⟨⟨i,z⟩,hz⟩)
  exact ⟨D,hd,fun y hy n c hz => h y hy ℚ n c _ (mapsTo_preimage _ _) rfl (detect_sigma c k hz)⟩

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.detect_many
