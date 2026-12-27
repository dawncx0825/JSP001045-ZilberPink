import JSP1045.LocalGrowth
import JSP1045.PanelGrowth
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.GrowthData.Coordinates
import OAI.NumberTheory.Transcendence.Geo.SA.Topology

/-! One-sided bounds for period entries read on a family of paths.
The coefficients and coordinate velocities may be unbounded as the
base goes to infinity. They only need semialgebraic majorants depending
continuously on the base near each chosen path. -/
noncomputable section
namespace JSP1045.PanelGrowth
open _root_.Topology Filter Set Matrix
open scoped unitInterval
open OAI.NumberTheory.Transcendence Geo
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink.Coefficients
open OAI.AlgebraicGeometry.ZilberPink.PurePeriod
open OAI.AlgebraicGeometry.ZilberPink.Jacobi.GrowthData

variable {T A : Type} [SACoord T] [SAObject univ T] [TopologicalSpace T]
  [SACoord A] [SAObject univ A]

structure Paths (T A : Type) [SACoord T] [TopologicalSpace T] [SACoord A] where
  ok : T × A → Prop
  sa : SA univ ok
  size : (T × A) × I → ℝ
  sa_size : SA univ size
  local_choice (x : T) : ∃ a, (∀ᶠ y in 𝓝 x, ok (y,a)) ∧
    ∀ t, ContinuousAt (fun z : T × I => size ((z.1,a),z.2)) (x,t)

namespace Paths
variable (p : Paths T A)

def allows (z : T × ℝ) : Prop :=
  ∃ a, p.ok (z.1,a) ∧ ∀ t, p.size ((z.1,a),t) < z.2

omit [SACoord T] [SAObject univ T] in
private theorem tube {x : T} {v : T × I → ℝ} (h : ∀ t, ContinuousAt v (x,t)) :
    ∃ K, ∀ᶠ y in 𝓝 x, ∀ t, v (y,t) < K := by
  have hc : Continuous (fun t => v (x,t)) := continuous_iff_continuousAt.mpr fun t =>
    (h t).comp (continuousAt_const.prodMk_nhds continuousAt_id)
  obtain ⟨K,k⟩ := (isCompact_range hc).bddAbove
  let W := interior {z | v z < K+1}
  have s : ({x} : Set T) ×ˢ (univ : Set I) ⊆ W := by
    rintro ⟨y,t⟩ ⟨rfl : y = x,-⟩
    exact mem_interior_iff_mem_nhds.mpr ((h t).eventually
      (gt_mem_nhds ((k ⟨t,rfl⟩).trans_lt (lt_add_one K))))
  obtain ⟨U,V,ho,-,hu,hv,hs⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ isOpen_interior s
  refine ⟨K+1,?_⟩
  filter_upwards [ho.mem_nhds (hu (mem_singleton x))] with y hy t
  change (y,t) ∈ {z | v z < K+1}
  exact interior_subset (hs (mk_mem_prod hy (hv (mem_univ t))))

theorem cost : LocalCost p.allows where
  sa := by
    have h := p.sa
    have g := p.sa_size
    unfold allows
    sadef
  monotone h := by
    rintro ⟨a,ha,ga⟩
    exact ⟨a,ha,fun t => (ga t).trans_le h⟩
  near x := by
    obtain ⟨a,ha,hc⟩ := p.local_choice x
    obtain ⟨K,hK⟩ := tube hc
    exact ⟨K,(ha.and hK).mono fun _ h => ⟨a,h.1,h.2⟩⟩

end Paths

variable {H : Hall}

theorem Paths.chooseBound {S : Type} [SACoord S] {x : S → H.Mark}
    (p : Paths H.Pt A) (sa : SemialgebraicMark x)
    {b : Growth S} (hb : b.marks x) :
    ∃ (a : S → A) (K : S → ℝ), b.Bound K ∧
      ∀ y, p.ok (H.loc (x y),a y) ∧ ∀ t, p.size ((H.loc (x y),a y),t) < K y := by
  obtain ⟨n,hn⟩ := p.cost.global (pressure_sa H) (pressure_two H) (pressure_compact H)
  have he := mild (H := H) (p := H.loc ∘ x) (b := b.base)
    (air_iff.mpr sa) (fun i => (hb i).soft)
  choose a ha using fun y => show ∃ a, p.ok (H.loc (x y),a) ∧
      ∀ t, p.size ((H.loc (x y),a),t) < pressure H (H.loc (x y)) ^ n from hn (H.loc (x y))
  exact ⟨a,_,Growth.bound_iff_soft.mpr (he.press.pow n),ha⟩

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.Paths.chooseBound
