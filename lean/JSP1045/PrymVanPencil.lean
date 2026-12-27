/-
SPDX-License-Identifier: Apache-2.0
Adapts OpenAI/math (OpenAI and contributors) at
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/MumfordTate/M/MonoPL.lean
Change for JSP1045: use H¹-surjectivity instead of a quasi-isomorphism
for the total space of the pencil. Globalization now applies to the
image of the connecting morphism in relative H².
-/
import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoPL

noncomputable section
namespace JSP1045.Prym.Vanishing
open OAI.NumberTheory.Transcendence MumfordTate.M
open Set Function Filter Topology Betti Pencil Milnor Curves Plane VanPacket
open scoped unitInterval

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]

structure PencilH1 (F : VanPacket X (B × ℂ)) (s : B)
    (N : Set (F.PB s)) : Prop extends IsPencil 2 F.f F.good s N where
  total : Surjective (pullH ℚ (subVal (F.Z s univ)) 1)
  joined : PathConnectedSpace F.good

namespace PencilH1

variable {F : VanPacket X (B × ℂ)} {s : B} {N : Set (F.PB s)}
    (p : PencilH1 F s N) {a b : F.good} {U V : Set ℂ} {n : ℤ}
include p

lemma vanishes {ha : F.Over s univ a} {x : F.E ℚ 2 a}
    (k : πH ℚ (subVal _) 2 x = 0) (e : Extends ha x) : x = 0 := by
  obtain ⟨y,rfl⟩ := e
  erw [subForget,subPull_def,πH_relPullH,pullH_id,LinearMap.id_apply] at k
  obtain ⟨z,rfl⟩ := (exact_δH_πH ℚ _ (show (1:ℤ)+1 = 2 by rfl) y).mp k
  obtain ⟨u,rfl⟩ := p.total z
  rw [δH_pullH,map_zero]

lemma exists_over (r : Region U) (u : U.Nonempty) : ∃ a, F.Over s U a := by
  by_contra h
  obtain ⟨z,zu⟩ := u
  exact infinite_of_mem_nhds z (r.isOpen.mem_nhds zu)
    (p.cofinite.subset fun w hw good => h ⟨⟨_,good⟩,rfl,hw⟩)

lemma path (r : Region U) (ha : F.Over s U a) (hb : F.Over s U b) :
    ∃ q : Path a b, ∀ i, F.Over s U (q i) := by
  obtain ⟨q,hq⟩ := r.joined p.cofinite
    ⟨ha.mem,fun h => h (mem_preimage.mpr (ha.base_eq.symm ▸ a.2))⟩
    ⟨hb.mem,fun h => h (mem_preimage.mpr (hb.base_eq.symm ▸ b.2))⟩
  exact ⟨{
    toFun i := ⟨line s (q i), not_not.mp (hq i).2⟩
    source' := Subtype.ext (by dsimp; rw [q.source,ha.base_eq])
    target' := Subtype.ext (by dsimp; rw [q.target,hb.base_eq])
  }, fun i => ⟨rfl,(hq i).1⟩⟩

lemma clean_abs (dis : Disjoint U (F.pr s '' N))
    (ha : F.Over s U a) (r : Support.ExhaustiblyCollapses (⟨_,ha.mem⟩ : U)) (j : ℤ) :
    Bijective (pullH ℚ (Support.inc ha.subset) j) := by
  let lift : C(F.Y a,F.pr s ⁻¹' U) :=
    ⟨fun x => ⟨⟨(x.1,a.1.2),
      (show F.f x.1 = a.1 from x.2).trans ha.base_eq.symm⟩,ha.mem⟩, by fun_prop⟩
  let h := subRep _ _ (F.fst_range_Z (U := U) s)
  have eh : IsHomeomorph h :=
    isHomeomorph_subRep ((F.fst s).comp (subVal _)) _ ((F.fst_embedding s).comp .subtypeVal) _
  rw [show Support.inc ha.subset = h.comp lift from rfl,pullH_comp,LinearMap.coe_comp]
  have := F.sep
  refine Bijective.comp (CanMove.bijective_pull_fiber ℚ
    (slice (F.pr s) U) (proper_slice _ (F.pr_proper s) U)
    r ?_ lift ?_ ?_ j) (pullH_bijective ℚ h eh j)
  · exact fun z => CanMove.slice (p.move _ (fun hz =>
      disjoint_left.mp dis z.2 ⟨_,hz,rfl⟩))
  · exact IsEmbedding.of_comp lift.continuous h.continuous (.inclusion ha.subset)
  · ext z
    constructor
    · rintro ⟨x,rfl⟩
      rfl
    · intro (hz : slice _ _ z = _)
      have e : F.pr s z.1 = a.1.2 := congrArg Subtype.val hz
      exact ⟨⟨_, (F.fst_square s z.1).trans ((congrArg _ e).trans ha.base_eq)⟩,
        Subtype.ext (Subtype.ext (Prod.ext rfl e.symm))⟩

lemma clean (r : Region U) (dis : Disjoint U (F.pr s '' N))
    (ha : F.Over s U a) (n : ℤ) :
    Bijective (subForget ℚ ha.subset n) := by
  apply subForget_bijective_of_inc
  exact p.clean_abs dis ha (.convex r.convex _)

lemma join (r : Region U) (v : Region V)
    (dis : Disjoint (U ∩ V) (F.pr s '' N))
    {ha : F.Over s U a} {ha' : F.Over s V a}
    {x : F.E ℚ n a} (ex : Extends ha x) (ex' : Extends ha' x) :
    Extends (ha.mono (subset_union_left (t := V))) x := by
  obtain ⟨y,hy⟩ := ex
  obtain ⟨z,hz⟩ := ex'
  obtain ⟨w,hw⟩ := Support.exists_lift ℚ
    (F.Z_mono s subset_union_left) (F.Z_mono s subset_union_right)
    (fun t => by
      rw [(F.Z_open s r.isOpen).interior_eq,(F.Z_open s v.isOpen).interior_eq]
      exact t.2.2.imp (fun h => ⟨t.2.1,h⟩) (fun h => ⟨t.2.1,h⟩))
    (F.Z_mono s inter_subset_left) (F.Z_mono s inter_subset_right)
    (fun _ h => ⟨h.1.1,h.1.2,h.2.2⟩) y z
    ((p.clean (r.inter v) dis ⟨ha.eq,ha.mem,ha'.mem⟩ n).1 (by
      rw [subForget_subForget,subForget_subForget,hy,hz]))
  exact ⟨w, by rw [← subForget_subForget ℚ ha.subset
    (F.Z_mono s subset_union_left),hw,hy]⟩

/-- Globalization: if a class extends after arbitrary transport near
each of the critical values, it is zero. -/
lemma globalize (x : F.E ℚ 2 a) (hx : πH ℚ (subVal _) 2 x = 0)
    (near : ∀ z ∈ N, ∃ D ∈ 𝓝 (F.pr s z),
      ∀ U ⊆ D, U ∈ 𝓝 (F.pr s z) →
        ∃ b, ∃ hb : F.Over s U b, ∀ q : πpath a b,
          Extends hb (F.tr ℚ 2 q x)) : x = 0 := by
  let win U := ∀ c, ∀ hc : F.Over s U c, ∀ q : πpath a c, Extends hc (F.tr ℚ 2 q x)
  have single {U} (r : Region U) {b} (hb : F.Over s U b)
      (h : ∀ q : πpath a b, Extends hb (F.tr ℚ 2 q x)) : win U := by
    intro c hc q
    obtain ⟨l,hl⟩ := p.path r hc hb
    obtain ⟨y,hy⟩ := h (q.trans (.mk l))
    exact ⟨y, (F.tr ℚ 2 (.mk l)).injective (by
      rw [F.tr_lift ℚ 2 l _ (fun i => (hl i).subset) _ hb.subset, hy,tr_trans_apply])⟩
  suffices w : win univ by
    obtain ⟨b,hb⟩ := p.exists_over .univ univ_nonempty
    let q : πpath a b := .mk ((p.joined.joined a b).some)
    exact (F.tr ℚ 2 q).injective (by rw [p.vanishes ((F.π_tr ℚ 2 q x).trans hx) (w b hb q), map_zero])
  refine Plane.cut win (F.pr s '' N)
    (p.cofinite.subset (by rintro _ ⟨z,hz,rfl⟩; exact p.bad z hz))
    (fun _ r dis _ hb _ => (p.clean r dis hb 2).2 _)
    ?_ ?_ .univ
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨D,d,h⟩ := near z hz
    refine ⟨D,d,fun U sub r zu => ?_⟩
    obtain ⟨b,hb,l⟩ := h U sub (r.isOpen.mem_nhds zu)
    exact single r hb l
  · intro U V u v r dis hu hv
    rcases U.eq_empty_or_nonempty with rfl|nu
    · rwa [empty_union]
    rcases V.eq_empty_or_nonempty with rfl|nv
    · rwa [union_empty]
    obtain ⟨b,hb⟩ := p.exists_over (u.inter v) (u.crossing v r nu nv)
    have bi := hb.mono inter_subset_left
    exact single r (bi.mono subset_union_left) fun q =>
      p.join u v dis (hu b bi q) (hv b (hb.mono inter_subset_right) q)

end PencilH1
end JSP1045.Prym.Vanishing
#print axioms JSP1045.Prym.Vanishing.PencilH1.globalize
