import JSP1045.PrymNeckSpeeds

/-! The finite and logarithmic terms for a single half of a crossing.
The same radius works for all shorter arcs and for the middle circle. -/
noncomputable section
set_option maxHeartbeats 265000
namespace JSP1045.Prym.Neck
open Filter Topology Metric
local notation "D" => ℂ × ℂ
local notation "𝓕" => 𝓝[>] (0:ℝ)

structure Profile (A : D → ℂ) (R : ℝ) : Prop where
  reg : ContinuousOn (regular A) (closedBall 0 R)
  slow : ∀ r, 0 < r → r ≤ R → Slow (fun ε => value (regular A) ε r)
  finite : ∀ r, 0 < r → r ≤ R →
    Tendsto (fun ε => value (regular A) ε r - A 0 * Real.log (r / ε)) 𝓕
      (𝓝 (value (tail (regular A)) 0 r))
  circle : ∀ x y, Tendsto (angular (regular A) x y) 𝓕 (𝓝 ((y-x) • (A 0 * Complex.I)))

theorem profile {A : D → ℂ} (a : AnalyticAt ℂ A 0) :
    ∀ᶠ R in 𝓕, Profile A R := by
  obtain ⟨C,pos,b⟩ := local_bounds a
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp b
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds]
    with R hR le
  have c : ContinuousOn (regular A) (closedBall 0 R) :=
    fun z hz => (sub (closedBall_subset_closedBall le.le hz)).1.continuousWithinAt
  have bound : ∀ z ∈ closedBall (0 : D) R, ‖regular A z - regular A 0‖ ≤ C * ‖z‖ :=
    fun z hz => (sub (closedBall_subset_closedBall le.le hz)).2
  refine ⟨c,fun u hu h => slow_radial hu (c.mono (closedBall_subset_closedBall h)) pos
    (fun _ hz => bound _ (closedBall_subset_closedBall h hz)),?_,?_⟩
  · intro u hu h
    rw [← regular_origin A]
    exact finite_part hu (c.mono (closedBall_subset_closedBall h)) pos
      (fun _ hz => bound _ (closedBall_subset_closedBall h hz))
  rw [← regular_origin A]
  exact Neck.circle hR c bound

theorem Profile.limit {A : D → ℂ} {R r : ℝ} (p : Profile A R)
    (h : A 0 = 0) (hr : 0 < r) (small : r ≤ R) :
    Tendsto (fun ε => value (regular A) ε r) 𝓕 (𝓝 (value (regular A) 0 r)) := by
  have f : tail (regular A) = regular A := by funext u; simp [tail,regular_origin,h]
  simpa only [h,zero_mul,sub_zero,f] using p.finite r hr small

lemma regular_axis (A : D → ℂ) (x : ℂ) : regular A (x,0) = A (x,0) := by simp [regular]

lemma regular_swap (A : D → ℂ) (z : D) : regular A z.swap = regular A z := by
  by_cases h : z.1 = z.2
  · rw [show z.swap = z from Prod.ext h.symm h]
  apply mul_left_cancel₀ (sub_ne_zero.mpr h)
  rw [regular_eq A z,← neg_sub,neg_mul,show z.2-z.1 = z.swap.1-z.swap.2 from rfl,
    regular_eq A z.swap,Prod.swap_swap,neg_sub]
  rfl

end JSP1045.Prym.Neck
#print axioms JSP1045.Prym.Neck.profile
#print axioms JSP1045.Prym.Neck.regular_swap
