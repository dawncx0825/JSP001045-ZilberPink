/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors)
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/HodgeMetric/UntwistVariation.lean
Changes for JSP1045. Local parameter spaces may be arbitrary, and the
radius is uniform. Only continuity on the punctured disk is assumed.
-/
import JSP1045.PrymDiskEquation

noncomputable section
namespace JSP1045.Prym.Disk
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix Groups
open OAI.AlgebraicGeometry.ZilberPink HodgeMetric Transport
open Filter _root_.Topology Metric
open scoped Matrix.Norms.Elementwise

variable {X : Type} [TopologicalSpace X] {n : Type} [DecidableEq n] [Fintype n]
    {r : ℝ} {F : X → ℂ → GL n ℂ} {N : Matrix n n ℂ}

theorem joint (pos : 0 < r)
    (hol : ∀ x z, ‖z‖ < r → AnalyticAt ℂ (fun w => (F x w).val) z)
    (punct : ∀ x z, ‖z‖ < r → z ≠ 0 →
      ContinuousAt (fun p : X × ℂ => (F p.1 p.2).val) (x,z)) (y : X) :
    ContinuousAt (fun p : X × ℂ => F p.1 p.2) (y,0) := by
  open scoped Matrix.Norms.Operator in
    apply Units.isOpenEmbedding_val.isEmbedding.continuousAt_iff.mpr
  have p : ‖(0 : ℂ)‖ < r := by simpa
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  let c := (F y 0).val
  obtain ⟨a,ha,h⟩ := nhds_basis_closedBall.mem_iff.mp <|
    (((hol y _ p).continuousAt).eventually (ball_mem_nhds c (half_pos hε))).and
      ((continuous_norm.tendsto 0).eventually (gt_mem_nhds p))
  have ar : a < r := by
    simpa [abs_of_pos ha] using (h (a := (a : ℂ)) (by simp [abs_of_pos ha])).2
  have ev : ∀ᶠ x in 𝓝 y, ∀ z ∈ sphere 0 a, (F x z).val ∈ ball c (ε/2) := by
    refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun z hz => ?_
    have wz := h (sphere_subset_closedBall hz)
    exact (punct y z wz.2 (ne_of_mem_sphere hz ha.ne')).eventually (isOpen_ball.mem_nhds wz.1)
  filter_upwards [continuousAt_fst.eventually ev,
    continuousAt_snd.eventually (closedBall_mem_nhds _ ha)] with ⟨x,z⟩ ex hz
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (circle_bound (f := fun w => (F x w).val - c)
    (fun w hw => (hol x w (hw.trans_lt ar)).differentiableAt.sub_const _)
    (fun w hw => ?_) (mem_closedBall_zero_iff.mp hz)) (half_lt_self hε)
  simpa [dist_eq_norm] using (mem_ball.mp (ex w (by simpa using hw))).le

theorem punctured {P : X → ℂ → GL n ℂ}
    (ct : ∀ x z, ‖Puiseux.q z‖ < r →
      ContinuousAt (fun p : X × ℂ => P p.1 p.2) (x,z))
    (raw : ∀ x z, ‖Puiseux.q z‖ ≤ r → (P x z).val = wave N z * (F x (Puiseux.q z)).val)
    (x : X) (w : ℂ) (hw : ‖w‖ < r) (nz : w ≠ 0) :
    ContinuousAt (fun p : X × ℂ => (F p.1 p.2).val) (x,w) := by
  obtain ⟨l,a,e⟩ := lift_q nz
  have hl := a.continuousAt.comp (continuous_snd.continuousAt (x := (x,w)))
  have sm : ‖Puiseux.q (l w)‖ < r := by rwa [e.self_of_nhds]
  have c : ContinuousAt (fun p : X × ℂ => wave N (-(l p.2))) (x,w) :=
    (analytic_wave N _).continuousAt.comp hl.neg
  refine (c.mul (Units.continuous_val.continuousAt.comp
    ((ct x _ sm).tendsto.comp (continuousAt_fst.prodMk_nhds hl)))).congr ?_
  filter_upwards [continuousAt_snd.eventually e,
    (Puiseux.continuous_q.norm.continuousAt.comp hl).eventually (gt_mem_nhds sm)] with p ep hp
  change wave N (-(l p.2)) * (P p.1 (l p.2)).val = _
  rw [raw p.1 (l p.2) hp.le,← Matrix.mul_assoc,← wave_add,neg_add_cancel,wave_zero,one_mul]; exact congrArg (fun z => (F p.1 z).val) ep

end JSP1045.Prym.Disk
#print axioms JSP1045.Prym.Disk.joint
#print axioms JSP1045.Prym.Disk.punctured
