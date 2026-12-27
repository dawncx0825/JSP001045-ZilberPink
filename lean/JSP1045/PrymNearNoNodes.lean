import JSP1045.PrymNearUnique

/-! The disjoint union case requires no intersection computation. -/
noncomputable section
namespace JSP1045.Prym.Near
open Set Function Filter Topology
open OAI.NumberTheory.Transcendence Betti MumfordTate.M

variable {X : Type} [TopologicalSpace X] [T2Space X] {p : C(X,ℂ)}
    {N : Set X} {V : Set ℂ}

theorem Nodal.no_nodes (h : Nodal p N) (none : ¬N.Nonempty) (hv : V ∈ 𝓝 (0:ℂ)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (s : H p 0 →ₗ[ℚ] H p ε), Specializes p V ε s →
      ∀ T, Transport p ε T → LinearMap.range s = LinearMap.ker (T - LinearMap.id) := by
  obtain ⟨r,hr,j,eq,D,hd,test⟩ := h.detect
  obtain ⟨D',hd',adm⟩ := h.admits
  obtain ⟨W,hw,c,f⟩ := exists_mem_nhds_isClosed_subset (inter_mem hd' (inter_mem hv hd))
  filter_upwards [adm W (f.trans inter_subset_left) hw c,small_spin hd] with ε a e
  obtain ⟨_,hb⟩ := a
  intro s hs T ht
  ext x
  rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero,← ht]
  constructor
  · rintro ⟨y,rfl⟩
    exact hs.fixed _
  · intro _
    have sub : fiber p ε ⊆ tube p D := preimage_mono (singleton_subset_iff.mpr e.1)
    obtain ⟨w,hw⟩ := lift_of_zero sub x
      (test _ e.1 2 _ fun i => (none ⟨i.val,i.prop⟩).elim)
    have g := hs.shrink hb (fun _ m => (f m).2.1)
    let i := Support.inc (show tube p W ⊆ tube p D from preimage_mono (fun _ m => (f m).2.2))
    refine ⟨restrict p W g.zero (pullH ℚ i 1 w),?_⟩
    rw [g.factor]
    unfold restrict
    rw [← pullH_comp_apply]
    exact hw

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.Nodal.no_nodes
