import JSP1045.PinkGrowthJets
import JSP1045.PinkGrowthSchwarz

/-! Siegel's finite-jet count in the presence of a uniform local growth estimate.
No quotient or algebraic model of the parameter space is required. -/
noncomputable section
namespace JSP1045.PinkGrowth
open Set Metric OAI.NumberTheory.Transcendence

variable {A J : Type} [Fintype A] [Fintype J] {d : ℕ}

/-- A nonzero linear combination is detected somewhere in the small charts,
and the larger charts cost at most the indicated factor. -/
def Detected (f : J → A → (Fin d → ℂ) → ℂ) (c : J → ℂ) (B : ℝ) : Prop :=
  ∃ (a : A) (v : Fin d → ℂ), ‖v‖ ≤ 1 ∧
    0 < ‖∑ j, c j * f j a v‖ ∧
    ∀ z : ℂ, ‖z‖ = 2 →
      ‖∑ j, c j * f j a (z • v)‖ ≤ B * ‖∑ j, c j * f j a v‖

theorem dependence (f : J → A → (Fin d → ℂ) → ℂ)
    (an : ∀ j a, AnalyticOnNhd ℂ (f j a) (closedBall 0 2))
    {N : ℕ} (large : Fintype.card A * N ^ d < Fintype.card J)
    {B : ℝ} (small : 2 * B < 2 ^ N) :
    ∃ c : J → ℂ, (∃ j, c j ≠ 0) ∧ ¬ Detected f c B := by
  choose p hp using fun j a => an j a 0 (by simp)
  obtain ⟨c,hc,e⟩ := jet_dependence N p (by simpa using large)
  refine ⟨c,hc,?_⟩
  rintro ⟨a,v,hv,pos,b⟩
  have h : DiffContOnCl ℂ (fun z : ℂ => ∑ j, c j * f j a (z • v)) (ball 0 2) := by
    apply DifferentiableOn.diffContOnCl
    intro z hz
    have zv : z • v ∈ closedBall 0 2 := by
      replace hz := Metric.closure_ball_subset_closedBall hz
      rw [mem_closedBall,dist_zero_right] at hz
      rw [mem_closedBall,dist_zero_right,norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg z) hv).trans hz
    have h1 : AnalyticAt ℂ (fun w : ℂ => ∑ j, c j * f j a (w • v)) z :=
      Finset.univ.analyticAt_fun_sum fun j _ => analyticAt_const.mul
        ((an j a _ zv).comp (f := fun w : ℂ => w • v) (analyticAt_id.smul analyticAt_const))
    exact h1.differentiableAt.differentiableWithinAt
  have le := schwarz_sum (fun j => hp j a) v c h
    (fun z hz => b z (by simpa using hz)) (fun n hn => e a n hn v)
  apply (not_lt_of_ge le)
  rw [div_lt_iff₀ (by positivity), ← mul_assoc, mul_comm _ ((2 : ℝ) ^ N)]
  exact mul_lt_mul_of_pos_right small pos

/-- The degree k box consists of (d+1)-variable monomials with each
exponent below k. This parametrization avoids binomial coefficients. -/
abbrev Box (d k : ℕ) := Fin (d+1) → Fin k

theorem box_dependence (b : ℕ)
    (f : ∀ k, Box d k → A → (Fin d → ℂ) → ℂ)
    (an : ∀ k, 0 < k → ∀ j a, AnalyticOnNhd ℂ (f k j a) (closedBall 0 2)) :
    ∃ k : ℕ, 0 < k ∧ ∃ c : Box d k → ℂ, (∃ j, c j ≠ 0) ∧
      ¬ Detected (f k) c ((2 : ℝ) ^ (b*k)) := by
  let k := Fintype.card A * (b+2)^d + 1
  have hk : 0 < k := Nat.succ_pos _
  refine ⟨k,hk,dependence (f k) (an k hk) (N := (b+2)*k) ?_ ?_⟩
  · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, mul_pow, pow_succ,
        mul_comm (k^d) k,← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (pow_pos hk _)
  · rw [← pow_succ']
    apply pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2)
    rw [Nat.add_mul]
    omega

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.box_dependence
