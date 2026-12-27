/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/HodgeMetric/DiskDescent.lean
Changes for JSP1045. A half-plane limit suffices, with the missing
analytic extension obtained by removing the isolated singularity.
-/
import JSP1045.PrymFanRadial
import Mathlib.Analysis.Complex.RemovableSingularity
import OAI.NumberTheory.Transcendence.Exponential.Siegel.MatrixAnalytic

noncomputable section
set_option maxHeartbeats 300000
namespace JSP1045.Prym.Disk
open OAI.AlgebraicGeometry.ZilberPink HodgeMetric Jacobi
open Transport OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix MatrixAnalytic
open scoped Matrix.Norms.Elementwise Real
open Filter _root_.Topology NormedSpace Metric

variable {n : Type} [DecidableEq n] [Fintype n] (N : Matrix n n ℂ)
local notation "τ₀" => (2 * π * Complex.I : ℂ)

lemma descend_limit {r : ℝ} {P : ℂ → GL n ℂ}
    (hp : ∀ z, ‖Puiseux.q z‖ < r → AnalyticAt ℂ (fun z => (P z).val) z)
    (ht : ∀ z, ‖Puiseux.q z‖ ≤ r → (P (z+1)).val = exp N * (P z).val)
    (G : GL n ℂ)
    (h : Tendsto (fun z => wave N (-z) * (P z).val) Jacobi.high (𝓝 G.val)) :
    ∃ F : ℂ → GL n ℂ, F 0 = G ∧
      (∀ z, ‖Puiseux.q z‖ ≤ r → (P z).val = wave N z * (F (Puiseux.q z)).val) ∧
      (∀ w, ‖w‖ < r → AnalyticAt ℂ (fun w => (F w).val) w) := by
  classical
  let Q z := wave N (-z) * (P z).val
  let S z := if ‖Puiseux.q z‖ ≤ r then Q z else 0
  have per : Function.Periodic S 1 := by
    intro z
    dsimp [S]
    rw [Puiseux.q_add_one]
    split
    next h =>
      dsimp [Q]
      rw [ht _ h, show exp N = wave N 1 by simp [wave], ← mul_assoc, ← wave_add]
      congr 2; ring
    next => rfl
  have eq z w (e : Puiseux.q z = Puiseux.q w) : S z = S w := by
    obtain ⟨n,h⟩ := Complex.exp_eq_exp_iff_exists_int.mp e
    rw [show z = w + n * 1 by
      apply mul_left_cancel₀ (show τ₀ ≠ 0 by simp [Real.pi_ne_zero])
      rw [h]; ring,
      per.int_mul]
  have point (w : ℂ) : ∃ f : GL n ℂ, (w = 0 → f.val = G.val) ∧
      ∀ z, Puiseux.q z = w → ‖w‖ ≤ r → Q z = f.val := by
    by_cases e : w = 0
    · exact ⟨G,fun _ => rfl,fun z hz => False.elim (Puiseux.q_ne z (hz.trans e))⟩
    obtain ⟨u,hu⟩ := q_surj e
    refine ⟨(show IsUnit (Q u) from (wave_unit _ _).mul (P u).isUnit).unit,
      fun hw => False.elim (e hw),fun z hz hw => ?_⟩
    change _ = Q u
    simpa [S,hu,hz,hw] using eq z u (hz.trans hu.symm)
  choose F e l using point
  refine ⟨F,Units.ext (e _ rfl),fun z hz => ?_,?_⟩
  · rw [← l _ z rfl hz]
    dsimp [Q]
    rw [← mul_assoc,← wave_add,add_neg_cancel,wave_zero,one_mul]
  have off (w : ℂ) (hw : ‖w‖ < r) (h0 : w ≠ 0) :
      AnalyticAt ℂ (fun w => (F w).val) w := by
    have ev := (continuous_norm.tendsto w).eventually (gt_mem_nhds hw)
    obtain ⟨j,hj,jq⟩ := lift_q h0
    have qa : AnalyticAt ℂ Q (j w) :=
      ((analytic_wave _ _).comp analyticAt_id.neg).matrix_mul
        (hp _ (by rwa [jq.self_of_nhds]))
    exact (qa.comp hj).congr (by
      filter_upwards [jq,ev] with v h hv using l _ (j v) h hv.le)

  intro w hw
  by_cases n : w = 0
  · subst w
    rw [norm_zero] at hw
    have cont : ContinuousAt (fun w => (F w).val) 0 := by
      rw [← continuousWithinAt_compl_self,ContinuousWithinAt,← Jacobi.map_high,
        tendsto_map'_iff,show (F 0).val = G.val from e _ rfl]
      apply h.congr'
      filter_upwards [show ∀ᶠ z in Jacobi.high, ‖Puiseux.q z‖ < r from
        ((Jacobi.high_e.mono_right nhdsWithin_le_nhds).norm.eventually (gt_mem_nhds (by simpa)))] with z hz
      exact l _ z rfl hz.le
    have diff : DifferentiableOn ℂ (fun w => (F w).val) (ball 0 r) :=
      (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (ball_mem_nhds _ hw)).mp
        ⟨fun y hy => (off y (mem_ball_zero_iff.mp hy.1) hy.2).differentiableAt.differentiableWithinAt,cont⟩
    exact diff.analyticAt (ball_mem_nhds _ hw)
  exact off w hw n

end JSP1045.Prym.Disk
#print axioms JSP1045.Prym.Disk.descend_limit
