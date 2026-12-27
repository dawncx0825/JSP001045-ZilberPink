/-
SPDX-License-Identifier: Apache-2.0
Path lifting argument adapted from OpenAI/math (OpenAI and contributors) at
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Curves/PathTopology.lean
Change for JSP1045: use contractibility to pass to products with parameter disks.
-/
import OAI.NumberTheory.Transcendence.Geo.RET.Removal
import OAI.NumberTheory.Transcendence.Curves.PathTopology
import OAI.NumberTheory.Transcendence.Geo.Betti.Path
import JSP1045.PrymVanLocal

noncomputable section
namespace JSP1045.Prym.Vanishing
open OAI.NumberTheory.Transcendence Analytic Betti Curves
open Set Function Filter _root_.Topology Path.Homotopic.Quotient



variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [Plots X] [CManifold X]

private theorem good_ball {x : X} (hx : 0 < cdim x) {s t : Set X}
    (hs : s ∈ 𝓝 x) (ht : tᶜ.Countable) :
    ∃ u : Set X, u ∈ 𝓝 x ∧ u ⊆ s ∧ ContractibleSpace u ∧ IsPathConnected (u ∩ t) := by
  obtain ⟨u,xu,ho,hsub,⟨e⟩⟩ := (hasDim_cdim x).disk hs
  have := e.contractibleSpace
  refine ⟨u,ho.mem_nhds xu,hsub,inferInstance,?_⟩
  rw [← Subtype.image_preimage_val]
  apply IsPathConnected.image _ continuous_subtype_val
  rw [← e.symm.isPathConnected_preimage, ← compl_compl t, preimage_compl, preimage_compl]
  refine Set.Countable.isPathConnected_compl_of_one_lt_rank ?_
    ((ht.preimage Subtype.val_injective).preimage e.symm.injective)
  apply Module.one_lt_rank_of_one_lt_finrank
  rw [← Module.finrank_mul_finrank ℝ ℂ]
  simp [Cn]
  omega


lemma box_disk {x : X × ℂ} (hx : 0 < cdim x.1) {V : Set (X × ℂ)} {U : Set X}
    (hv : V ∈ 𝓝 x) (hu : Uᶜ.Countable) :
    ∃ W ∈ 𝓝 x, W ⊆ V ∧ IsSimplyConnected W ∧ IsPathConnected (W ∩ Prod.fst ⁻¹' U) := by
  obtain ⟨A,ha,B,hb,sub⟩ := mem_nhds_prod_iff.mp hv
  obtain ⟨D,hd,da,c,p⟩ := good_ball hx ha hu
  obtain ⟨E,⟨xe,eo,ec⟩,eb⟩ := (basis_contractible x.2).mem_iff.mp hb
  refine ⟨D ×ˢ E,prod_mem_nhds hd (eo.mem_nhds xe),
    (prod_mono da eb).trans sub,?_,?_⟩
  · have := (Homeomorph.Set.prod D E).contractibleSpace
    exact inferInstanceAs (SimplyConnectedSpace ↥(D ×ˢ E))
  · rw [show D ×ˢ E ∩ Prod.fst ⁻¹' U = (D ∩ U) ×ˢ E from
      Set.ext fun z => ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩]
    exact p.prod (isPathConnected_iff_pathConnectedSpace.mpr inferInstance)

theorem removable_of_sections (g : C(Y,X × ℂ)) {U : Set X}
    (hu : Uᶜ.Countable) (dim : ∀ x ∉ U, 0 < cdim x)
    (loc : ∀ y : Y, (g y).1 ∉ U → ∃ W : Set (X × ℂ), W ∈ 𝓝 (g y) ∧
      ∃ σ : C(W,Y), (∀ z, g (σ z) = z.val) ∧ range σ ∈ 𝓝 y) :
    Removable {y | (g y).1 ∈ U} := by
  intro y n V hv
  obtain ⟨W,hw,σ,hσ,r⟩ := loc y n
  have emb : IsEmbedding σ := IsEmbedding.of_comp σ.continuous g.continuous
    (show IsEmbedding (g ∘ σ) from (show g ∘ σ = Subtype.val from funext hσ).symm ▸
      IsEmbedding.subtypeVal)
  obtain ⟨z,hz⟩ := mem_of_mem_nhds r
  have wz : σ ⁻¹' V ∈ 𝓝 z := σ.continuous.continuousAt (by rwa [hz])
  obtain ⟨A,ha,sub⟩ := (mem_nhds_subtype ..).mp wz
  rw [← hσ,hz] at ha
  obtain ⟨B,hb,bw,c,p⟩ := box_disk (dim _ n) (inter_mem hw ha) hu
  let T := ((↑) : W → X × ℂ) ⁻¹' B
  have t : ((↑) : W → X × ℂ) '' T = B :=
    image_preimage_eq_of_subset ((bw.trans inter_subset_left).trans Subtype.range_val.symm.subset)
  refine ⟨σ '' T,?_,image_subset_iff.mpr ((preimage_mono (bw.trans inter_subset_right)).trans sub),?_,?_⟩
  · filter_upwards [r,g.continuous.continuousAt hb] with a ra ga
    obtain ⟨b,rfl⟩ := ra
    exact ⟨b,show b.val ∈ B by rwa [← hσ],rfl⟩
  · rw [emb.isSimplyConnected_image,← IsEmbedding.subtypeVal.isSimplyConnected_image,t]
    exact c
  · rw [← image_inter_preimage]
    apply IsPathConnected.image _ σ.continuous
    rw [IsInducing.subtypeVal.isPathConnected_iff]
    have h : σ ⁻¹' {y | (g y).1 ∈ U} = Subtype.val ⁻¹' (Prod.fst ⁻¹' U) :=
      Set.ext fun z => by simp only [mem_preimage,mem_ofPred_eq,hσ]
    rw [h,image_inter_preimage,t]
    exact p

end JSP1045.Prym.Vanishing
#print axioms JSP1045.Prym.Vanishing.removable_of_sections
