/-
SPDX-License-Identifier: Apache-2.0
The construction of a ball in a Morse chart adapts SharpPencil.ball by
OpenAI and contributors at
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/MumfordTate/M/MonoPL.lean
Used here on an arbitrary finite set of simultaneous nodes.
-/
import JSP1045.PrymNearRes

noncomputable section
namespace JSP1045.Prym.Near
open Set Function Filter Topology
open OAI.NumberTheory.Transcendence Betti MumfordTate.M Milnor
open scoped unitInterval

variable {X : Type} [TopologicalSpace X] {p : C(X,ℂ)} {N : Set X}

def HasBall (p : C(X,ℂ)) (x : X) := ∀ U ∈ 𝓝 x,
  ∃ (r : ℝ) (hr : 0 < r) (j : C(Ball 2 r,X)), IsOpenEmbedding j ∧ j ⟨0, Metric.mem_ball_self hr⟩ = x ∧
    range j ⊆ U ∧ ∀ z, p (j z) = quad z.1

structure Nodal (p : C(X,ℂ)) (N : Set X) : Prop where
  proper : IsProperMap p
  finite : N.Finite
  move : ∀ x, p x = 0 → x ∉ N → CanMove p ∅ x
  node : ∀ x ∈ N, HasBall p x

lemma HasBall.zero {x : X} (h : HasBall p x) : p x = 0 := by
  obtain ⟨r,hr,j,_,e,_,eq⟩ := h univ univ_mem
  rw [← e,eq]
  exact quad_zero

lemma hasBall_of_morse {x : X} (h : Pencil.MorseAt 2 p x) (zero : p x = 0) : HasBall p x := by
  intro U hu
  obtain ⟨e,ez,hz,h⟩ := h
  have nt : e.target ∈ 𝓝 0 := e.open_target.mem_nhds (hz ▸ e.map_source ez)
  have ht : Tendsto e.symm (𝓝 0) (𝓝 x) := by
    rw [← hz]
    simpa only [e.left_inv ez] using (e.symm.continuousAt (e.map_source ez)).tendsto
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem nt (ht hu))
  have emb : IsOpenEmbedding ((Ball 2 r).domRestrict e.symm) :=
    e.symm.isOpenEmbedding_restrict.comp
      (IsOpenEmbedding.inclusion (sub.trans inter_subset_left)
        (Metric.isOpen_ball.preimage continuous_subtype_val))
  refine ⟨r,hr,⟨_,emb.continuous⟩,emb,?_,?_,?_⟩
  · exact (congrArg e.symm hz.symm).trans (e.left_inv ez)
  · rintro _ ⟨z,rfl⟩
    exact (sub z.prop).2
  intro z
  have zt := (sub z.prop).1
  change p (e.symm z.val) = _
  rw [h _ (e.map_target zt), zero, zero_add,e.right_inv zt]
  rfl

variable [T2Space X]

theorem Nodal.atlas (h : Nodal p N) :
    ∃ (r : N → ℝ) (_ : ∀ i, 0 < r i) (j : ∀ i, C(Ball 2 (r i),X)),
      (∀ i, IsOpenEmbedding (j i)) ∧ (∀ i : N, i.val ∈ range (j i)) ∧
      (∀ i z, p (j i z) = quad z.1) ∧
      Pairwise (fun i k => Disjoint (range (j i)) (range (j k))) := by
  obtain ⟨U,u,dj⟩ := h.finite.t2_separation
  choose r hr j hj hz sub eq using fun i : N =>
    h.node i i.prop (U i) ((u i).2.mem_nhds (u i).1)
  refine ⟨r,hr,j,hj,fun i => ⟨_,hz i⟩,eq,?_⟩
  intro i k ne
  exact (dj i.prop k.prop (fun e => ne (Subtype.ext e))).mono (sub i) (sub k)

lemma Nodal.detect (h : Nodal p N) :
    ∃ (r : N → ℝ) (_ : ∀ i, 0 < r i) (j : ∀ i, C(Ball 2 (r i),X)),
      (∀ i z, p (j i z) = quad z.1) ∧
      ∃ D ∈ 𝓝 (0 : ℂ), ∀ y ∈ D, ∀ (n : ℤ) (c : subH ℚ (p ⁻¹' {y}) n),
      (∀ i, subPull ℚ (j i) (mapsTo_preimage _ (p ⁻¹' {y})) n c = 0) →
      Support.res ℚ (p ⁻¹' D) (p ⁻¹' {y}) n c = 0 := by
  have := h.finite.to_subtype
  obtain ⟨r,hr,j,hj,hit,eq,dj⟩ := h.atlas
  exact ⟨r,hr,j,eq,detect_many p h.proper j hj dj fun x hx miss =>
    h.move x hx fun m => miss ⟨x,m⟩ (hit ⟨x,m⟩)⟩

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.Nodal.detect
