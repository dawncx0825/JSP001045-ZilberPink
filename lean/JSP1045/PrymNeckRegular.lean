import JSP1045.PrymNeckQuotient
import JSP1045.PrymNeckSlow

/-! The regularized coefficient satisfies the estimates required for
both a crossing and an angular arc on every sufficiently small disk. -/
noncomputable section
set_option maxHeartbeats 380000
namespace JSP1045.Prym.Neck
open Set Filter Topology Metric
local notation "B" => ℂ × ℂ
variable {A : B → ℂ}

theorem local_bounds (a : AnalyticAt ℂ A 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝 (0 : B), ContinuousAt (regular A) z ∧
      ‖regular A z - regular A 0‖ ≤ C * ‖z‖ := by
  obtain ⟨K,s,hs,lip⟩ := a.hasStrictFDerivAt.exists_lipschitzOnWith
  let L := ‖divided A 0‖ + 1
  have l : ‖divided A 0‖ < L := lt_add_one _
  have b : ∀ᶠ z in 𝓝 (0 : B), ‖divided A z‖ < L :=
    (divided_diag a rfl).norm.eventually (gt_mem_nhds l)
  have h : Tendsto Prod.swap (𝓝 (0 : B)) (𝓝 (0 : B)) := continuous_swap.continuousAt
  have hl := (norm_nonneg _).trans l.le
  refine ⟨K + L,add_nonneg K.coe_nonneg hl,?_⟩
  filter_upwards [a.eventually_analyticAt,h.eventually a.eventually_analyticAt,b,hs] with z az bz bound hz
  refine ⟨regular_continuous az bz,?_⟩
  have u := lip.dist_le_mul z hz 0 (mem_of_mem_nhds hs)
  rw [dist_eq_norm,dist_zero_right] at u
  rw [regular_origin,regular,add_sub_right_comm,add_mul]
  apply (norm_add_le _ _).trans
  refine add_le_add u ?_
  rw [norm_mul,mul_comm L]
  exact mul_le_mul (by rw [Prod.norm_def];exact le_max_right _ _) bound.le
    (norm_nonneg _) (norm_nonneg _)

theorem integrals (a : AnalyticAt ℂ A 0) :
    ∀ᶠ R : ℝ in 𝓝[>] 0,
      let u := regular A
      Slow (fun ε => value u ε R + value (u ∘ Prod.swap) ε R) ∧
      Tendsto (fun ε => value u ε R + value (u ∘ Prod.swap) ε R - 2 * A 0 * Real.log (R / ε))
        (𝓝[>] (0 : ℝ)) (𝓝 (value (tail u) 0 R + value (tail (u ∘ Prod.swap)) 0 R)) ∧
      ∀ x y : ℝ, Tendsto (angular u x y) (𝓝[>] (0 : ℝ)) (𝓝 ((y-x) • (A 0 * Complex.I))) := by
  obtain ⟨C,pos,b⟩ := local_bounds a
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp b
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds]
    with R hR le
  have c : ContinuousOn (regular A) (closedBall 0 R) :=
    fun z hz => (sub (closedBall_subset_closedBall le.le hz)).1.continuousWithinAt
  have bound : ∀ z ∈ closedBall (0 : B) R, ‖regular A z - regular A 0‖ ≤ C * ‖z‖ :=
    fun z hz => (sub (closedBall_subset_closedBall le.le hz)).2
  dsimp only
  rw [← regular_origin A]
  exact ⟨slow_cross hR c pos bound,cross hR c pos bound,circle hR c bound⟩

end JSP1045.Prym.Neck
#print axioms JSP1045.Prym.Neck.integrals
