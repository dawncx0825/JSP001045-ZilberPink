/-
SPDX-License-Identifier: Apache-2.0
Excision argument adapted from OpenAI/math (OpenAI and contributors) at
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/MumfordTate/M/MonoPuncture.lean
Change for JSP1045: descend ordinary classes from the total space of
a pencil to the base of the double cover using local sections.
-/
import JSP1045.PrymVanRemoval
import OAI.NumberTheory.Transcendence.Geo.Betti.Interior

noncomputable section
namespace JSP1045.Prym.Vanishing
open OAI.NumberTheory.Transcendence Analytic Betti MumfordTate.M
open Set Function Filter _root_.Topology
open Support (inc)

variable {M Y X B : Type} [TopologicalSpace M] [TopologicalSpace Y]
    [TopologicalSpace X] [TopologicalSpace B] {U V : Set M}

lemma extend_open (ou : IsOpen U) (ov : IsOpen V) (cov : ∀ x, x ∈ U ∨ x ∈ V)
    {n : ℤ} {a : cohom ℚ U n} {b : cohom ℚ V n}
    (e : pullH ℚ (inc (inter_subset_left (t := V))) n a =
      pullH ℚ (inc inter_subset_right) n b) :
    ∃ z, pullH ℚ (subVal U) n z = a := by
  have exc (i : ℤ) : Bijective (relPullH ℚ (inc (inter_subset_right (s := U)))
      (subVal U) (subVal V) (inc inter_subset_left) rfl i) := by
    have u : IsOpenEmbedding (inc (inter_subset_right (s := U) (t := V))) :=
      .inclusion inter_subset_right ((ou.inter ov).preimage continuous_subtype_val)
    refine relPull_opens (inc (inter_subset_right (s := U) (t := V))) (subVal U) (subVal V) (inc inter_subset_left) (TopCart.of_isEmbedding u.isEmbedding .subtypeVal
      continuous_subtype_val (fun _ => rfl) ?_) ou.isOpenEmbedding_subtypeVal
      ov.isOpenEmbedding_subtypeVal ?_ i
    · rintro x ⟨y,he⟩
      exact ⟨⟨x.val,(show y.val = x.val from he) ▸ y.prop,x.prop⟩,rfl⟩
    · intro x
      simpa only [subVal,ContinuousMap.coe_mk,Subtype.range_val] using cov x
  apply (exact_pullH_δH ℚ (subVal U) rfl a).mp
  apply (exc _).1
  erw [map_zero, relPullH_δH, e]
  exact (exact_pullH_δH ℚ _ rfl _).mpr ⟨b,rfl⟩

abbrev over (q : C(Y,M)) (U : Set M) := subMap q (mapsTo_preimage _ U)

theorem descend (q : C(Y,M)) (ou : IsOpen U) (ov : IsOpen V) (cov : ∀ x, x ∈ U ∨ x ∈ V)
    (σ : C(V,Y)) (hs : ∀ v, q (σ v) = v.val) {n : ℤ}
    (gen : Surjective (pullH ℚ (over q U) n))
    (det : Injective (pullH ℚ (subVal (q ⁻¹' U)) n)) :
    Surjective (pullH ℚ q n) := by
  intro a
  obtain ⟨b,hb⟩ := gen (pullH ℚ (subVal (q ⁻¹' U)) n a)
  let r : C(↥(U ∩ V), ↥(q ⁻¹' U)) := ⟨fun x => ⟨σ ⟨x.val,x.prop.2⟩,
    show q (σ _) ∈ U by rw [hs];exact x.prop.1⟩,
    (σ.continuous.comp (inc inter_subset_right).continuous).subtype_mk _⟩
  have eq : (over q U).comp r = inc inter_subset_left :=
    ContinuousMap.ext fun x => Subtype.ext (hs _)
  have e : pullH ℚ (inc (inter_subset_left (t := V))) n b =
      pullH ℚ (inc inter_subset_right) n (pullH ℚ σ n a) := by
    rw [← eq,pullH_comp_apply,hb,← pullH_comp_apply,← pullH_comp_apply]
    rfl
  obtain ⟨z,hz⟩ := extend_open ou ov cov e
  refine ⟨z,det ?_⟩
  rw [← hb,← hz,← pullH_comp_apply,← pullH_comp_apply]
  rfl

/-- At finitely many exceptional points one may pick independent local
sections, without any compatibility condition on them. -/
theorem finite_sections [T2Space M] (q : C(Y,M)) (fin : Uᶜ.Finite)
    (loc : ∀ x ∉ U, ∃ W : Set M, IsOpen W ∧ x ∈ W ∧
      ∃ σ : C(W,Y), ∀ w, q (σ w) = w.val) :
    ∃ V : Set M, IsOpen V ∧ (∀ x, x ∈ U ∨ x ∈ V) ∧
      ∃ σ : C(V,Y), ∀ v, q (σ v) = v.val := by
  obtain ⟨D,hD,hd⟩ := fin.t2_separation
  choose W oW xW k hk using fun i : ↥Uᶜ => loc i.val i.prop
  let V := ⋃ i, D i.val ∩ W i
  have o (i : ↥Uᶜ) := (hD i.val).2.inter (oW i)
  refine ⟨V,isOpen_iUnion o,fun x => or_iff_not_imp_left.mpr (fun h =>
    mem_iUnion.mpr ⟨⟨x,h⟩,(hD x).1,xW _⟩),?_⟩
  choose j dj wj using fun x : V => mem_iUnion.mp x.prop
  let f : V → Y := fun x => k (j x) ⟨x.val,wj x⟩
  suffices Continuous f from ⟨⟨f,this⟩,fun x => hk _ _⟩
  rw [continuous_iff_continuousAt]
  intro x
  let i := j x
  have n : ∀ᶠ y : V in 𝓝 x, y.val ∈ D i.val ∩ W i :=
    (o i).preimage continuous_subtype_val |>.mem_nhds ⟨dj x,wj x⟩
  have g (y : V) (hy : y.val ∈ D i.val ∩ W i) : f y = k i ⟨y.val,hy.2⟩ := by
    have eq : j y = i := Subtype.ext (by
      by_contra ne
      exact disjoint_left.mp (hd (j y).prop i.prop ne) (dj y) hy.1)
    have eq' (j : ↥Uᶜ) (hj : j = i) (w : y.val ∈ W j) : k j ⟨y.val,w⟩ = k i ⟨y.val,hy.2⟩ := by
      subst j; rfl
    exact eq' _ eq _
  apply tendsto_def.mpr
  intro A hA
  have ha : k i ⁻¹' A ∈ 𝓝 (⟨x.val,wj x⟩ : W i) :=
    (k i).continuous.continuousAt hA
  obtain ⟨S,hs,sx⟩ := (mem_nhds_subtype ..).mp ha
  filter_upwards [n,continuous_subtype_val.continuousAt hs] with y hy sy
  rw [mem_preimage,g y hy]
  exact sx (show (⟨y.val,hy.2⟩ : W i) ∈ _ from sy)

/-- The total-space hypothesis needed for Picard–Lefschetz follows from
a map to the base curve, generically a line bundle, with local sections
at the exceptional fibers. The model Y can be chosen independently. -/
theorem total_of_model [T2Space M] [Plots Y] [CManifold Y]
    (F : VanPacket X (B × ℂ)) (s : B) (i : C(Y,X)) (hi : IsEmbedding i)
    (hr : range i = F.Z s univ) (r : C(X,M)) (q : C(Y,M)) (comm : r.comp i = q)
    (fin : Uᶜ.Finite) (big : HolLarge (q ⁻¹' U))
    (gen : Surjective (pullH ℚ (over q U) 1))
    (loc : ∀ x ∉ U, ∃ W : Set M, IsOpen W ∧ x ∈ W ∧
      ∃ σ : C(W,Y), ∀ w, q (σ w) = w.val) :
    Surjective (pullH ℚ (subVal (F.Z s univ)) 1) := by
  obtain ⟨V,ov,cov,σ,hσ⟩ := finite_sections q fin loc
  have ou := isClosed_compl_iff.mp fin.isClosed
  have g := descend q ou ov cov σ hσ gen (large_injective big (ou.preimage q.continuous))
  let j := subRep i _ hr
  intro a
  obtain ⟨b,hb⟩ := g (pullH ℚ j 1 a)
  refine ⟨pullH ℚ r 1 b, (pullH_bijective ℚ j (isHomeomorph_subRep i _ hi hr) 1).1 ?_⟩
  rw [← hb,← comm,← pullH_comp_apply,← pullH_comp_apply]
  rfl

end JSP1045.Prym.Vanishing
#print axioms JSP1045.Prym.Vanishing.total_of_model
