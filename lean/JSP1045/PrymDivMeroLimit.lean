import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.Basic

/-! Absence of a pole follows from sublinear growth on any one
approach. No estimate on a full annulus is required. -/
noncomputable section
set_option maxHeartbeats 100000
namespace JSP1045.Prym.Graph
open Filter Topology Bornology
variable {I : Type} {F : Filter I} [F.NeBot] {a : I → ℂ}

theorem no_pole {f : ℂ → ℂ} (h : MeromorphicAt f 0)
    (ha : Tendsto a F (𝓝[≠] 0))
    (small : Tendsto (fun t => a t * f (a t)) F (𝓝 0)) :
    ∃ c : ℂ, Tendsto f (𝓝[≠] 0) (𝓝 c) := by
  let g := id * f
  have hg : MeromorphicAt g 0 := analyticAt_id.meromorphicAt.mul h
  have pos : 0 < meromorphicOrderAt g 0 := by
    rcases lt_trichotomy (meromorphicOrderAt g 0) 0 with l|e|p
    · exfalso
      apply not_tendsto_atTop_of_tendsto_nhds small.norm
      rw [tendsto_norm_atTop_iff_cobounded]
      exact (tendsto_cobounded_of_meromorphicOrderAt_neg l).comp ha
    · obtain ⟨c,nc,hc⟩ := tendsto_ne_zero_of_meromorphicOrderAt_eq_zero hg e
      exact False.elim (nc (tendsto_nhds_unique (hc.comp ha) small))
    · exact p
  rw [show g = id * f from rfl,meromorphicOrderAt_mul analyticAt_id.meromorphicAt h,
    meromorphicOrderAt_id] at pos
  apply tendsto_nhds_of_meromorphicOrderAt_nonneg h
  cases e : meromorphicOrderAt f 0 with
  | top => exact le_top
  | coe k =>
    rw [e] at pos
    have lt : (0 : ℤ) < 1 + k := by exact_mod_cast pos
    have le : (0 : ℤ) ≤ k := by omega
    exact_mod_cast le

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.no_pole
