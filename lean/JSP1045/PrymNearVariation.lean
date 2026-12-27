import JSP1045.PrymNearUnique

/-! Variation dies on the smooth locus of the central fiber. Cut all
nodes at once. With no singularities left the transport on that cut
is trivial, and specialization on the cut is still injective. -/
noncomputable section
namespace JSP1045.Prym.Near
open Set Function Filter Topology
open OAI.NumberTheory.Transcendence Betti MumfordTate.M

variable {X : Type} [TopologicalSpace X] [T2Space X] {p : C(X,ℂ)}
    {d : C(X,X)} {N : Set X} {V : Set ℂ}

lemma Nodal.movable_fixed (h : Nodal p N) (none : ∀ x, x ∉ N) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ x : H p ε, Track p ε x x := by
  obtain ⟨r,hr,j,eq,D,hd,test⟩ := h.detect
  filter_upwards [small_spin hd] with ε he
  intro x
  exact track_const he.1 he.2 _ (lift_of_zero _ _
    (test _ he.1 2 _ fun i => (none i.val i.prop).elim))

theorem Nodal.smooth_variation (h : Nodal p N)
    (hd : Involutive d) (e : ∀ x, p (d x) = p x)
    (sw : ∀ x ∈ N, SwapChart p d x) (hv : V ∈ 𝓝 (0:ℂ)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (s : H p 0 →ₗ[ℚ] H p ε), Specializes p V ε s →
      ∀ T, Transport p ε T → ∀ y, s y ∈ LinearMap.range (T - LinearMap.id) →
        puncture p N y = 0 := by
  obtain ⟨C⟩ := corners h.finite (subset_refl N) sw
  have hc := C.nodal h
  obtain ⟨V₁,h₁,a⟩ := h.admits
  obtain ⟨V₂,h₂,b⟩ := hc.admits
  obtain ⟨W,hw,cl,f⟩ := exists_mem_nhds_isClosed_subset (inter_mem hv (inter_mem h₁ h₂))
  filter_upwards [a W (fun _ m => (f m).2.1) hw cl,b W (fun _ m => (f m).2.2) hw cl,
    hc.transport (C.retained hd sw),
    hc.movable_fixed (fun x => disjoint_left.mp C.avoids x.prop)]
      with ε sa sb tu fixed
  obtain ⟨_,ha⟩ := sa
  obtain ⟨r,hr⟩ := sb
  obtain ⟨U,hu⟩ := tu
  rintro s hs T ht y ⟨x,hx⟩
  have hsr := hs.shrink ha (f.trans inter_subset_left)
  have comm : U (C.cut ε x) = C.cut ε (T x) :=
    hu.natural ht (subVal C.A) (fun _ => rfl) x
  have spec : r (C.cut 0 y) = C.cut ε (s y) :=
    hr.natural hsr (subVal C.A) (fun _ => rfl) y
  apply C.cut_injective hd e
  apply hr.inj
  rw [C.cut_zero,spec,← hx,LinearMap.sub_apply,LinearMap.id_apply,map_sub,
    ← comm,(hu _ _).mp (fixed _),sub_self,map_zero,map_zero]

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.Nodal.smooth_variation
