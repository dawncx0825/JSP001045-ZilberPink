import JSP1045.PrymNearCrossing

/-! The transverse two-component chart criterion implies that every
restriction from a punctured tube comes from the full tube. -/
noncomputable section
set_option maxHeartbeats 300000
namespace JSP1045.Prym.Near
open Set Function Filter Topology
open OAI.NumberTheory.Transcendence Betti Analytic

variable {X : Type} [TopologicalSpace X] [Plots X]
    {p : C(X,ℂ)} {U : Set ℂ} {A B : Set (tube p U)}

theorem Crossing.fill [Purity] [TracePurity]
    (h : Crossing (p.comp (subVal (tube p U))) A B) : Fills p U := by
  let S : Set (tube p U) := Bᶜ
  let D := remainder p U B
  have hS : IsOpen S := h.symm.pure.closed.isOpen_compl
  have ha (x : D) : x.val.val ∈ A := ((h.central _).mp x.prop).resolve_right x.val.prop
  let k : C(D,A) := ⟨fun x => ⟨_,ha x⟩,by fun_prop⟩
  have r : range k = (subVal A ⁻¹' B)ᶜ := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact y.val.prop
    · intro hx
      exact ⟨⟨⟨x.val,hx⟩,(h.central x.val).mpr (.inl x.prop)⟩,rfl⟩
  have emb : IsOpenEmbedding k := by
    refine ⟨IsEmbedding.of_comp k.continuous (subVal A).continuous ?_,?_⟩
    · change IsEmbedding ((subVal S) ∘ (subVal D))
      exact IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
    · rw [r]
      exact hS.preimage (subVal A).continuous
  have pc : PathConnectedSpace D := h.remove k emb r
  have := h.symm.connected
  have := isCompact_iff_compactSpace.mp h.first
  have normal (b : S) (e : b ∈ D) : NormalCoord D b (componentTime p U B) := by
    obtain ⟨v,hv⟩ := h.smooth _ e (fun m => b.prop m.2)
    have g : HolIsoAt (subVal S) b := .subtype_val (hS.mem_nhds b.prop)
    refine .mk (p := v ∘ (subVal S)) (hv.comp g) (.of_forall fun y => ?_)
    exact ⟨fun a => funext fun _ => a,fun a => congrFun a 0⟩
  have hr : PureSupport 1 D := by
    refine ⟨h.space.isOpen hS,h.regular.of_isOpenEmbedding emb,?_,fun b e => ⟨_,normal b e⟩⟩
    exact isClosed_singleton.preimage
      (p.continuous.comp (continuous_subtype_val.comp continuous_subtype_val))
  exact components_fill B h.symm.pure (fun z hz => (h.central z).mpr (.inr hz))
    h.regular h.dim (subVal A) _ h.fin h.nonempty (BranchChart.cross h.axes) hr normal

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.Crossing.fill
