/-
SPDX-License-Identifier: Apache-2.0
Adapts the excision argument by OpenAI and contributors,
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/MumfordTate/M/MonoPuncture.lean
Changes for JSP1045: work directly over an arbitrary disk in the time
plane, including simultaneous critical points above a single value.
-/
import JSP1045.PrymDivNearTransport
import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoSlit

noncomputable section
namespace JSP1045.Prym.Near.Tube
open Set Function Filter Topology
open OAI.NumberTheory.Transcendence Betti MumfordTate.M
open Support (inc)
open scoped unitInterval

variable {X : Type} [TopologicalSpace X] (p : C(X,ℂ))
    {U V W : Set ℂ} {a : ℂ}

abbrev incl (h : U ⊆ V) := inc (show tube p U ⊆ tube p V from preimage_mono h)
abbrev res (h : U ⊆ V) := pullH ℚ (incl p h) 1

lemma eval_res (e : a ∈ U) (h : U ⊆ V) (x : cohom ℚ (tube p V) 1) :
    restrict p U e (res p h x) = restrict p V (h e) x :=
  (pullH_comp_apply ..).symm

lemma clean [T2Space X] (hp : IsProperMap p)
    (m : ∀ x, p x ∈ U → CanMove p ∅ x)
    (e : a ∈ U) (c : Support.ExhaustiblyCollapses (⟨a,e⟩ : U)) :
    Bijective (restrict p U e) := by
  have sub : fiber p a ⊆ tube p U := preimage_mono (singleton_subset_iff.mpr e)
  refine CanMove.bijective_pull_fiber ℚ (slice p U) (proper_slice p hp U)
    c (fun x => CanMove.slice (m x.val x.prop)) (inc sub) (.inclusion sub) ?_ 1
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact Subtype.ext y.prop
  · intro (h : slice p U x = ⟨a,e⟩)
    exact ⟨⟨x.val,congrArg Subtype.val h⟩,rfl⟩

lemma incl_open (h : U ⊆ V) (u : IsOpen U) : IsOpenEmbedding (incl p h) :=
  .inclusion (preimage_mono h) ((u.preimage p.continuous).preimage continuous_subtype_val)

variable (u : IsOpen U) (v : IsOpen V) (h : U ⊆ W) (j : V ⊆ W)
    (cov : W ⊆ U ∪ V)
include u v cov

omit u v cov in
private lemma range_incl (x : tube p W) :
    x ∈ range (incl p h) ↔ p x.1 ∈ U :=
  ⟨by rintro ⟨x,rfl⟩; exact x.2, fun m => ⟨⟨x.1,m⟩,rfl⟩⟩

lemma excise (n : ℤ) :
    Bijective (relPullH ℚ (incl p (inter_subset_right (s := U)))
      (incl p h) (incl p j) (incl p inter_subset_left) rfl n) := by
  have uh := incl_open p h u
  have vj := incl_open p j v
  refine relPull_interior _ _ _ _ (TopCart.of_isEmbedding
    (incl_open p _ (u.inter v)).isEmbedding uh.isEmbedding
    vj.continuous (fun _ => rfl) ?_) uh.isEmbedding vj.isEmbedding ?_ n
  · exact fun x m => (range_incl ..).mpr
      ⟨(range_incl p h (incl p j x)).mp m,x.2⟩
  · intro x
    rw [uh.isOpen_range.interior_eq,vj.isOpen_range.interior_eq,range_incl,range_incl]
    exact cov x.2

include j in
lemma glue {x : cohom ℚ (tube p U) 1} {y : cohom ℚ (tube p V) 1}
    (e : res p (inter_subset_left (t := V)) x = res p inter_subset_right y) :
    ∃ z, res p h z = x := by
  apply (exact_pullH_δH ℚ (incl p h) rfl x).mp
  apply (excise p u v h j cov _).1
  erw [map_zero, relPullH_δH, e]
  exact (exact_pullH_δH ℚ _ rfl _).mpr ⟨y,rfl⟩

lemma joint (dis : Disjoint U V) {x y : cohom ℚ (tube p W) 1}
    (e : res p h x = res p h y) (d : res p j x = res p j y) :
    x = y := by
  have : IsEmpty (tube p (U ∩ V)) :=
    ⟨fun z => disjoint_left.mp dis z.2.1 z.2.2⟩
  obtain ⟨z,hz⟩ := (exact_πH_pullH ℚ (incl p h) 1 (x-y)).mp (by rw [map_sub,e,sub_self])
  have zz : z = 0 := by
    apply (excise p u v h j cov 1).1
    have hb : Injective (πH ℚ (incl p (inter_subset_right (s := U) (t := V))) 1) :=
      (fiberπ_qiso _ 1).1
    apply hb
    erw [map_zero,πH_relPullH,hz,map_sub,d,sub_self]
  exact sub_eq_zero.mp (by rw [← hz,zz,map_zero])

end JSP1045.Prym.Near.Tube
#print axioms JSP1045.Prym.Near.Tube.glue
#print axioms JSP1045.Prym.Near.Tube.clean
