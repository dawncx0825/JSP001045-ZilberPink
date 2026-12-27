import JSP1045.PrymNearBranch
import JSP1045.PrymNearInvariant
import OAI.NumberTheory.Transcendence.Curves.PathTopology

/-! Derive purity, connectivity of the smooth part of a component,
and the transverse compact curve test from central coordinates. -/
noncomputable section
set_option maxHeartbeats 320000
namespace JSP1045.Prym.Near
open Set Function Filter Topology
open OAI.NumberTheory.Transcendence Betti Analytic

variable {X : Type} [TopologicalSpace X] [Plots X]
    {A B : Set X} {p : C(X,ℂ)}

def SmoothTime (p : C(X,ℂ)) (x : X) : Prop :=
  ∃ v : X → Cn 1, HolIsoAt (fun y => ((fun _ : Fin 1 => p y), v y)) x

structure Crossing (p : C(X,ℂ)) (A B : Set X) : Prop where
  space : BettiRegular X
  first : IsCompact A
  second : IsCompact B
  ca : IsConnected A
  cb : IsConnected B
  central : ∀ x, p x = 0 ↔ x ∈ A ∨ x ∈ B
  finite : (A ∩ B).Finite
  meets : (A ∩ B).Nonempty
  smooth : ∀ x, p x = 0 → x ∉ A ∩ B → SmoothTime p x
  axes : ∀ x ∈ A ∩ B, BranchChart A B x

namespace Crossing
variable (h : Crossing p A B)
include h

lemma symm : Crossing p B A where
  space := h.space
  first := h.second
  second := h.first
  ca := h.cb
  cb := h.ca
  central x := (h.central x).trans or_comm
  finite := inter_comm A B ▸ h.finite
  meets := inter_comm A B ▸ h.meets
  smooth x e m := h.smooth x e (fun k => m ⟨k.2,k.1⟩)
  axes x k := (h.axes _ ⟨k.2,k.1⟩).symm

lemma left_chart (x : A) :
    ∃ u v : X → Cn 1, HolIsoAt (fun y => (u y,v y)) x.val ∧
      ∀ᶠ y in 𝓝 x.val, y ∈ A ↔ u y = 0 := by
  have := h.space.t2
  by_cases k : x.val ∈ B
  · obtain ⟨u,v,e,r⟩ := h.axes _ ⟨x.prop,k⟩
    exact ⟨u,v,e,r.mono fun _ a => a.1⟩
  obtain ⟨v,hv⟩ := h.smooth _ ((h.central x).mpr (.inl x.prop)) (fun m => k m.2)
  refine ⟨fun y _ => p y,v,hv,?_⟩
  filter_upwards [h.second.isClosed.isOpen_compl.mem_nhds k] with y hy
  exact ⟨fun a => funext fun _ => (h.central y).mpr (.inl a),
    fun a => ((h.central y).mp (congrFun a 0)).resolve_right hy⟩

lemma dim : PureDim A 1 := by
  intro x
  obtain ⟨u,v,e,r⟩ := h.left_chart x
  obtain ⟨c,hc,_⟩ := (branch_chart (x := x) e r).exists_chart
  exact ⟨c,hc⟩

lemma regular : BettiRegular A := by
  have := h.space.metrizable
  apply BettiRegular.of_basis
  intro x s hs
  obtain ⟨u,hx,ho,sub,⟨e⟩⟩ := (h.dim x).disk hs
  exact ⟨u,ho.mem_nhds hx,sub,e.contractibleSpace⟩

lemma pure : PureSupport 1 A := by
  have := h.space.t2
  refine ⟨h.space,h.regular,h.first.isClosed,fun x hx => ?_⟩
  obtain ⟨u,v,e,r⟩ := h.left_chart ⟨x,hx⟩
  exact ⟨u,.mk e r⟩

lemma connected : PathConnectedSpace A := by
  have := h.dim.cManifold
  have := CManifold.lpc A
  exact pathConnectedSpace_iff_connectedSpace.mpr (isConnected_iff_connectedSpace.mp h.ca)

lemma fin : (subVal A ⁻¹' B).Finite :=
  (h.finite.preimage (show InjOn (subVal A) _ from Subtype.val_injective.injOn)).subset
    fun x hx => ⟨x.prop,hx⟩

lemma nonempty : (subVal A ⁻¹' B).Nonempty :=
  let ⟨x,hx⟩ := h.meets
  ⟨⟨x,hx.1⟩,hx.2⟩

lemma remove {Y : Type} [TopologicalSpace Y] (k : C(Y,A)) (emb : IsOpenEmbedding k)
    (r : range k = (subVal A ⁻¹' B)ᶜ) : PathConnectedSpace Y := by
  have := h.dim.cManifold
  have := CManifold.lpc A
  have := emb.locallyPathConnectedSpace
  apply pathConnectedSpace_iff_connectedSpace.mpr
  have pc := paths_removal (X := A) (fun x => by rw [(h.dim x).cdim_eq];decide)
    k emb.isEmbedding.isInducing (by rw [r,compl_compl];exact h.fin.countable)
  exact pc.2.1.mpr (isConnected_iff_connectedSpace.mp h.ca)

end Crossing
end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.Crossing.pure
#print axioms JSP1045.Prym.Near.Crossing.remove
