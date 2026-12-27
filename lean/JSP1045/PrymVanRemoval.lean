/-
SPDX-License-Identifier: Apache-2.0
Path lifting argument adapted from OpenAI/math (OpenAI and contributors) at
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Curves/PathTopology.lean
Change for JSP1045: two nested neighborhoods suffice for large opens.
-/
import OAI.NumberTheory.Transcendence.Geo.RET.Removal
import OAI.NumberTheory.Transcendence.Curves.PathTopology
import OAI.NumberTheory.Transcendence.Geo.Betti.Path
import JSP1045.PrymVanPencil

noncomputable section
namespace JSP1045.Prym.Vanishing
open OAI.NumberTheory.Transcendence Analytic Betti Curves
open Set Function Filter _root_.Topology Path.Homotopic.Quotient

variable {M : Type} [TopologicalSpace M] [Plots M] [CManifold M] {U : Set M}

theorem large_paths (h : HolLarge U) (o : IsOpen U) (x y : U) :
    Surjective (fun γ : πpath x y => γ.map (subVal U)) := by
  let f := subVal U
  have hf : DenseRange f := by
    change Dense (range ((↑) : U → M))
    rw [Subtype.range_val]; exact h.dense
  have := CManifold.lpc M
  revert x y
  apply path_induction_dense hf (fun x y δ => ∃ γ : πpath x y, γ.map f = δ)
  · rintro x y z _ _ ⟨⟨p⟩,rfl⟩ ⟨⟨q⟩,rfl⟩
    exact ⟨mk (p.trans q),congrArg mk (p.map_trans q f.continuous)⟩
  · intro a
    obtain ⟨V,⟨av,ov,cv⟩,-⟩ := (basis_contractible a).mem_iff.mp univ_mem
    have hv : IsSimplyConnected V := inferInstanceAs (SimplyConnectedSpace V)
    obtain ⟨W,ow,aw,wv,cw⟩ := h.locally_connected a (ov.mem_nhds av)
    have hw : IsPathConnected (f ⁻¹' W) := by
      change IsPathConnected (((↑) : U → M) ⁻¹' W)
      rw [IsInducing.subtypeVal.isPathConnected_iff,Subtype.image_preimage_val, inter_comm]
      exact (ow.inter o).isConnected_iff_isPathConnected.mp cw
    refine ⟨W,ow.mem_nhds aw,fun x y p hp => ?_⟩
    obtain ⟨q,hq⟩ := hw.joinedIn x (hp p.source_mem_range) y (hp p.target_mem_range)
    refine ⟨mk q, ?_⟩
    rw [← mk_map]
    exact path_class_eq hv (range_subset_iff.mpr fun t => wv (hq t)) (hp.trans wv)

/-- Removing an analytic exceptional locus detects all H¹ classes, even
for disconnected source. -/
theorem large_injective (h : HolLarge U) (o : IsOpen U) :
    Injective (pullH ℚ (subVal U) 1) := by
  have := CManifold.lpc M
  intro a b e
  refine loopValue_ext fun y q => ?_
  obtain ⟨z,zy,hz⟩ := h.dense.inter_open_nonempty _ (IsOpen.pathComponent y)
    ⟨y,mem_pathComponent_self _⟩
  let x : U := ⟨z,hz⟩
  let p : Path (subVal U x) y := (show Joined y z from zy).symm.some
  rw [← loopValue_conj p q]
  obtain ⟨⟨r⟩,hr⟩ := large_paths h o x x (mk ((p.trans q).trans p.symm))
  change mk (r.map (subVal U).continuous) = mk ((p.trans q).trans p.symm) at hr
  rw [← loopValue_homotopic (eq.mp hr),← loopValue_pull,← loopValue_pull]
  exact congrArg (loopValue r) e

end JSP1045.Prym.Vanishing
#print axioms JSP1045.Prym.Vanishing.large_injective
