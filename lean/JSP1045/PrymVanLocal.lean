/-
SPDX-License-Identifier: Apache-2.0
Path lifting argument adapted from OpenAI/math (OpenAI and contributors) at
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Curves/PathTopology.lean
Change for JSP1045: path perturbation needs local hypotheses only at omitted points.
-/
import OAI.NumberTheory.Transcendence.Geo.RET.Removal
import OAI.NumberTheory.Transcendence.Curves.PathTopology
import OAI.NumberTheory.Transcendence.Geo.Betti.Path
import JSP1045.PrymVanPencil

noncomputable section
namespace JSP1045.Prym.Vanishing
open OAI.NumberTheory.Transcendence Analytic Betti Curves
open Set Function Filter _root_.Topology Path.Homotopic.Quotient


variable {Y : Type} [TopologicalSpace Y] {U : Set Y}

def Removable (U : Set Y) : Prop :=
  ∀ x ∉ U, ∀ V ∈ 𝓝 x, ∃ S ∈ 𝓝 x, S ⊆ V ∧ IsSimplyConnected S ∧ IsPathConnected (S ∩ U)

lemma Removable.enter (h : Removable U) (x : Y) {V : Set Y} (hv : V ∈ 𝓝 x) :
    ∃ y : U, JoinedIn V x y.val := by
  by_cases m : x ∈ U
  · exact ⟨⟨x,m⟩,JoinedIn.refl (mem_of_mem_nhds hv)⟩
  obtain ⟨S,hs,sub,c,g⟩ := h x m V hv
  obtain ⟨y,ys,yu⟩ := g.nonempty
  exact ⟨⟨y,yu⟩,(c.isPathConnected.joinedIn x (mem_of_mem_nhds hs) y ys).mono sub⟩

lemma Removable.paths (h : Removable U) (o : IsOpen U) (x y : U) :
    Surjective (fun γ : πpath x y => γ.map (subVal U)) := by
  let f := subVal U
  have aux
      (P : ∀ x y : U, πpath (f x) (f y) → Prop)
      (trans : ∀ x y z γ δ, P x y γ → P y z δ → P x z (γ.trans δ))
      (loc : ∀ a, ∃ s ∈ 𝓝 a, ∀ x y (p : Path (f x) (f y)), range p ⊆ s → P x y (.mk p)) :
      ∀ x y γ, P x y γ := by
    let R (a b : Y) (γ : πpath a b) :=
      ∃ s ∈ 𝓝 a, ∃ t ∈ 𝓝 b, ∀ x y (p : Path (f x) a) (q : Path b (f y)),
        range p ⊆ s → range q ⊆ t → P x y ((mk p).trans (γ.trans (mk q)))
    have all : ∀ a b γ, R a b γ := by
      apply path_induction
      · rintro a b c γ δ ⟨s,hs,u,hu,hγ⟩ ⟨v,hv,t,ht,hδ⟩
        refine ⟨s,hs,t,ht,fun x z p q hp hq => ?_⟩
        obtain ⟨y,r,hr⟩ := h.enter b (inter_mem hu hv)
        change Path b (f y) at r
        have h := trans _ y _ _ _
          (hγ _ _ _ r hp (range_subset_iff.mpr fun i => (hr i).1))
          (hδ _ _ r.symm _ (range_subset_iff.mpr fun i => (hr (unitInterval.symm i)).2) hq)
        simp only [mk_symm, trans_assoc] at h
        rw [← trans_assoc (mk r)] at h
        simpa [trans_assoc γ δ] using h
      · intro x
        obtain ⟨s,hs,h⟩ := loc x
        refine ⟨interior s,interior_mem_nhds.mpr hs,fun a b r hr =>
          ⟨s,mem_interior_iff_mem_nhds.mp (hr r.source_mem_range),
            s,mem_interior_iff_mem_nhds.mp (hr r.target_mem_range),
            fun y z p q hp hq => ?_⟩⟩
        rw [← mk_trans, ← mk_trans]
        apply h
        rw [Path.trans_range, Path.trans_range]
        exact union_subset hp (union_subset (hr.trans interior_subset) hq)
    intro x y γ
    obtain ⟨s,hs,t,ht,h⟩ := all _ _ γ
    simpa using h x y (.refl _) (.refl _)
      (range_subset_iff.mpr fun _ => mem_of_mem_nhds hs)
      (range_subset_iff.mpr fun _ => mem_of_mem_nhds ht)

  revert x y
  refine aux (fun x y δ => ∃ γ : πpath x y, γ.map f = δ) ?_ ?_
  · rintro x y z _ _ ⟨⟨p⟩,rfl⟩ ⟨⟨q⟩,rfl⟩
    exact ⟨mk (p.trans q),congrArg mk (p.map_trans q f.continuous)⟩
  · intro a
    by_cases m : a ∈ U
    · refine ⟨U,o.mem_nhds m,fun x y p hp => ?_⟩
      let q : Path x y := ⟨⟨fun t => ⟨p t,hp (mem_range_self t)⟩,
        p.continuous.subtype_mk _⟩,Subtype.ext p.source,Subtype.ext p.target⟩
      exact ⟨mk q,rfl⟩
    obtain ⟨S,hs,-,c,g⟩ := h a m univ univ_mem
    have hw : IsPathConnected (f ⁻¹' S) := by
      change IsPathConnected (((↑) : U → Y) ⁻¹' S)
      rwa [IsInducing.subtypeVal.isPathConnected_iff,Subtype.image_preimage_val,inter_comm]
    refine ⟨S,hs,fun x y p hp => ?_⟩
    obtain ⟨q,hq⟩ := hw.joinedIn x (hp p.source_mem_range) y (hp p.target_mem_range)
    refine ⟨mk q, ?_⟩
    rw [← mk_map]
    exact path_class_eq c (range_subset_iff.mpr hq) hp

lemma Removable.injective (h : Removable U) (o : IsOpen U) :
    Injective (pullH ℚ (subVal U) 1) := by
  intro a b e
  refine loopValue_ext fun y q => ?_
  obtain ⟨x,l,-⟩ := h.enter y univ_mem
  let p : Path (subVal U x) y := l.symm
  rw [← loopValue_conj p q]
  obtain ⟨⟨r⟩,hr⟩ := h.paths o x x (mk ((p.trans q).trans p.symm))
  change mk (r.map (subVal U).continuous) = mk ((p.trans q).trans p.symm) at hr
  rw [← loopValue_homotopic (eq.mp hr),← loopValue_pull,← loopValue_pull]
  exact congrArg (loopValue r) e

end JSP1045.Prym.Vanishing
#print axioms JSP1045.Prym.Vanishing.Removable.injective
