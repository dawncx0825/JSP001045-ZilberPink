import JSP1045.PrymNearProduct
/-! A base change by a local inverse of the time chart, extended
continuously away from zero. Only its germ enters the node calculation. -/
noncomputable section
namespace JSP1045.Prym.Near
open Set Function Filter Topology
open OAI.NumberTheory.Transcendence Betti
variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    (q : X → B) (j : C(ℂ,B))

abbrev Graph := {z : X × ℂ // q z.1 = j z.2}
def projection : C(Graph q j,ℂ) :=
  ⟨fun z => z.val.2,continuous_snd.comp continuous_subtype_val⟩

lemma projection_proper [T2Space B] (h : IsProperMap q) : IsProperMap (projection q j) := by
  have hc : IsClosed {z : X × ℂ | q z.1 = j z.2} :=
    isClosed_eq (h.continuous.comp continuous_fst) (j.continuous.comp continuous_snd)
  refine isProperMap_of_comp_of_inj (g := fun t => (j t,t)) (projection q j).continuous
    (j.continuous.prodMk continuous_id) ?_ (fun _ _ e => (Prod.mk.inj e).2)
  have hh : IsProperMap (fun z : Graph q j => (q z.val.1,z.val.2)) :=
    (h.prodMap isProperMap_id).comp hc.isProperMap_subtypeVal
  exact (show (fun t => (j t,t)) ∘ projection q j = (fun z : Graph q j => (q z.val.1,z.val.2))
    from funext fun z => Prod.ext z.prop.symm rfl).symm ▸ hh

lemma projection_move {x : Graph q j} (h : CanMove q ∅ x.val.1) :
    CanMove (projection q j) ∅ x :=
  (CanMove.pullback_subtype (p := x) h j.continuous).empty

lemma graph_chart (p : C(X,ℂ)) (b : B) (t : B → ℂ) (eq : ∀ x, p x = t (q x))
    (c : Continuous q) (jb : j 0 = b) (l : ∀ᶠ y in 𝓝 b, j (t y) = y)
    (r : ∀ᶠ z in 𝓝 0, t (j z) = z) (x : Graph q j) (hx : x.1.2 = 0) :
    ∃ e : OpenPartialHomeomorph (Graph q j) X, x ∈ e.source ∧ (∀ z, e z = z.1.1) ∧
      ∀ z ∈ e.source, p (e z) = z.1.2 := by
  classical
  have hq : q x.1.1 = b := x.prop.trans ((congrArg j hx).trans jb)
  have ht : p x.1.1 = 0 := by rw [eq,hq,← jb];exact r.self_of_nhds
  obtain ⟨U,hu,ou,u0⟩ := mem_nhds_iff.mp r
  have hl : ∀ᶠ y in 𝓝 x.1.1, q y = j (p y) ∧ p y ∈ U := by
    have a : Tendsto q (𝓝 x.1.1) (𝓝 b) := hq ▸ c.continuousAt.tendsto
    filter_upwards [a.eventually l, p.continuous.continuousAt.preimage_mem_nhds
      (ou.mem_nhds (ht.symm ▸ u0))] with y hy h
    exact ⟨by rw [eq,hy],h⟩
  obtain ⟨V,hv,ov,vx⟩ := mem_nhds_iff.mp hl
  let g (y : X) : Graph q j := if hy : y ∈ V then ⟨(y,p y),(hv hy).1⟩ else x
  have hg {y} (hy : y ∈ V) : (g y).val = (y,p y) := by simp [g,hy]
  let D : Set (Graph q j) := {z | z.1.1 ∈ V ∧ z.1.2 ∈ U}
  have he (z : Graph q j) (hz : z ∈ D) : p z.1.1 = z.1.2 := by
    rw [eq,z.prop]
    exact hu hz.2
  refine ⟨{ toFun := fun z => z.1.1
            invFun := g
            source := D
            target := V
            map_source' := fun _ h => h.1
            map_target' := ?_
            left_inv' := ?_
            right_inv' := fun _ h => congrArg Prod.fst (hg h)
            continuousOn_toFun := (continuous_fst.comp continuous_subtype_val).continuousOn
            continuousOn_invFun := ?_
            open_source := (ov.preimage (continuous_fst.comp continuous_subtype_val)).inter
              (ou.preimage (continuous_snd.comp continuous_subtype_val))
            open_target := ov },⟨vx,hx.symm ▸ u0⟩,fun _ => rfl,he⟩
  · intro y hy
    change (g y).1.1 ∈ V ∧ (g y).1.2 ∈ U
    rw [hg hy]
    exact ⟨hy,(hv hy).2⟩
  · intro z hz
    apply Subtype.ext
    rw [hg hz.1,he z hz]
  · apply IsInducing.subtypeVal.continuousOn_iff.mpr
    exact (continuous_id.prodMk p.continuous).continuousOn.congr fun _ h => hg h

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.graph_chart
