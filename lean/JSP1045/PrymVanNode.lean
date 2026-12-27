/-
SPDX-License-Identifier: Apache-2.0
Adapts OpenAI/math (OpenAI and contributors) at
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/MumfordTate/M/MonoPL.lean
Change for JSP1045: work in degree two on a family of curves, without
a total-space quasi-isomorphism. Rotating a two-dimensional quadratic
Milnor ball shows that the variation squares to zero.
-/
import JSP1045.PrymVanPencil

noncomputable section
namespace JSP1045.Prym.Vanishing
open OAI.NumberTheory.Transcendence MumfordTate.M
open Set Function Filter Topology Betti Pencil Milnor Curves Plane VanPacket
open scoped unitInterval

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]

namespace PencilH1

variable {F : VanPacket X (B × ℂ)} {s : B} {N : Set (F.PB s)}
    (p : PencilH1 F s N) {a b : F.good} {U V : Set ℂ} {z : F.PB s}
include p

lemma ball (hz : z ∈ N) :
    ∃ r > 0, ∃ j : C(Ball 2 r,F.PB s), IsOpenEmbedding j ∧ z ∈ range j ∧
      ∀ x, F.pr s (j x) = F.pr s z + quad x.1 := by
  obtain ⟨e,ez,hz,h⟩ := p.morse z hz
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp
    (e.open_target.mem_nhds (hz ▸ e.map_source ez))
  have emb : IsOpenEmbedding ((Ball 2 r).domRestrict e.symm) :=
    e.symm.isOpenEmbedding_restrict.comp
      (IsOpenEmbedding.inclusion sub (Metric.isOpen_ball.preimage continuous_subtype_val))
  refine ⟨r,hr,⟨_,emb.continuous⟩,emb,
    ⟨⟨e z,by rw [hz]; exact Metric.mem_ball_self hr⟩,e.left_inv ez⟩,
    fun x => (h _ (e.map_target (sub x.2))).trans ?_⟩
  rw [e.right_inv (sub x.2)]
  rfl

lemma circle (hz : z ∈ N) (u : U ∈ 𝓝 (F.pr s z)) {r : ℝ} (hr : 0 < r) :
    ∃ ε, Real.sqrt ε < r ∧ ∃ m : Meridian F.good (line s (F.pr s z)) ε,
      ∀ i, F.Over s U (m.circle i) := by
  obtain ⟨q,a,ha,h⟩ := p.links z z hz hz
  obtain ⟨d,hd,sub⟩ := Metric.mem_nhds_iff.mp u
  obtain ⟨ε,hε,le⟩ := exists_between (show 0 < min (r^2) (min a d) by positivity)
  obtain ⟨l,l'⟩ := lt_min_iff.mp le
  obtain ⟨a',d'⟩ := lt_min_iff.mp l'
  exact ⟨ε,(Real.sqrt_lt hε.le hr.le).mpr l,
    ⟨hε,fun w ne le => q.source ▸ h 0 w ne (le.trans_lt a')⟩,
    fun i => ⟨rfl,sub (by
      change F.pr s z + spin ε i ∈ _
      simpa [dist_eq_norm,norm_spin hε] using d')⟩⟩

def Live (_ : PencilH1 F s N) : Prop :=
  ∀ z ∈ N, ∀ ε, ∀ m : Meridian F.good (line s (F.pr s z)) ε,
    ∃ x, F.tr ℚ 2 m.loop x ≠ x

lemma node (hz : z ∈ N) :
    ∃ D ∈ 𝓝 (F.pr s z), ∀ U ⊆ D, U ∈ 𝓝 (F.pr s z) →
      ∃ ε, ∃ m : Meridian F.good (line s (F.pr s z)) ε, ∃ hu : F.Over s U m.base,
        (∀ x, p.Live → F.tr ℚ 2 m.loop x = x → Extends hu x) ∧
        (∃ k : F.E ℚ 2 m.base →ₗ[ℚ] ℚ, ∀ x, k x = 0 → F.tr ℚ 2 m.loop x = x) ∧
        ∀ x, F.tr ℚ 2 m.loop (F.tr ℚ 2 m.loop x - x) = F.tr ℚ 2 m.loop x - x := by
  -- Detect the obstruction by restriction to a ball.
  obtain ⟨r,hr,j,hj,zj,eq⟩ := p.ball hz
  have := F.sep
  obtain ⟨D,hD,detect⟩ := Plane.detection (F.pr s) (F.pr_proper s) (F.pr s z) j hj
    (fun y hy yj => p.move _ (fun hn => yj ((p.inj hz hn hy.symm) ▸ zj)))
  refine ⟨D,hD,fun U sub u => ?_⟩
  obtain ⟨ε,l,m,hm⟩ := p.circle hz u hr
  have hu : F.Over s U m.base := m.circle.source ▸ hm 0
  let W := F.pr s ⁻¹' {m.base.1.2}
  have fst : F.fst s ⁻¹' F.Y m.base = W := by
    ext y
    change F.f (F.fst s y) = _ ↔ F.pr s y = _
    rw [F.fst_square]
    exact ⟨fun e => congrArg Prod.snd e,
      fun e => (congrArg _ e).trans hu.base_eq⟩
  have mf : MapsTo (F.fst s) W (F.Y m.base) :=
    fst ▸ mapsTo_preimage _ _
  have lev : j ⁻¹' W = level 2 r ε := by
    ext y
    change F.pr s (j y) = F.pr s z + (ε : ℂ) ↔ _
    rw [eq,add_right_inj]
    rfl
  have mj : MapsTo j (level 2 r ε) W := lev ▸ mapsTo_preimage _ _
  let i := (F.fst s).comp j
  have mi : MapsTo i (level 2 r ε) (F.Y m.base) := mf.comp mj
  let defect := subPull ℚ i mi 2
  have lift x (hx : defect x = 0) : Extends hu x := by
    have e := detect _ (sub hu.mem) ℚ 2 (subPull ℚ (F.fst s) mf 2 x)
      _ mj lev (by rw [subPull_comp_apply]; exact hx)
    rw [Support.res, subPull_comp_apply] at e
    apply (exact_subForget_subPull ℚ hu.subset 2 x).mp
    refine Support.zero_of_range ℚ _ _ _ _ ?_ ?_ e ?_
    · exact (F.fst_embedding s).comp .subtypeVal
    · rw [ContinuousMap.coe_comp, preimage_comp, fst]
    · rw [F.fst_range_Z]
      rintro _ ⟨x,rfl⟩
      exact F.Z_mono s sub x.2
  have fixed x (hx : defect x = 0) : F.tr ℚ 2 m.loop x = x := by
    obtain ⟨y,rfl⟩ := lift x hx
    exact F.tr_lift ℚ 2 m.circle _ (fun t => (hm t).subset) _ _ y
  have o := level_orientation ℚ 2 m.pos l
  obtain ⟨k⟩ := o.free
  refine ⟨ε,m,hu,?_,⟨k.toLinearMap ∘ₗ defect, fun x hx =>
    fixed x (k.map_eq_zero_iff.mp hx)⟩,?_⟩
  · intro x live hx
    apply lift
    obtain ⟨y,hy⟩ := live z hz ε m
    apply k.map_eq_zero_iff.mp
    by_contra nz
    have h := fixed (y - (k (defect y) / k (defect x)) • x)
      (k.map_eq_zero_iff.mp (by
        simp only [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ nz,sub_self]))
    rw [map_sub,map_smul,hx,sub_left_inj] at h
    exact hy h
  intro x
  apply fixed
  rw [map_sub, sub_eq_zero]
  have e := F.test ℚ 2 m.circle i (i.comp (antipode 2 r)) mi (mi.comp maps_antipode)
    (i.comp (rotate 2 r)) (by simp) (by simp)
    (fun t y hy => by
      change F.f (F.fst s (j (rotate 2 r (t,y)))) = _
      rw [F.fst_square,eq,quad_rotate hy]
      rfl) x
  rw [← subPull_comp_apply ℚ _ maps_antipode _ mi, o.sign] at e
  norm_num at e
  exact e.symm

end PencilH1
end JSP1045.Prym.Vanishing
#print axioms JSP1045.Prym.Vanishing.PencilH1.node
