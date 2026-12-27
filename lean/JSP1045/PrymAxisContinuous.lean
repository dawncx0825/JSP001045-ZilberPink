/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/HodgeMetric/UntwistVariation.lean
Changes for JSP1045. The moving disk is pulled to a separate marked base.
-/
import JSP1045.PrymAxisFrame
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.UntwistVariation
noncomputable section
set_option maxHeartbeats 450000
namespace JSP1045.Prym.Disk
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients HodgeMetric Transport
open Lattice.Chart Coordinates Filter _root_.Topology Set
open scoped Matrix.Norms.Elementwise
local notation "η" => algebraMap ℚ ℂ
variable {S J : Hall} {b : CurveInduction S} [Fintype b.ι]
    {o : Hom J b.Y.H} {r : J.Mark → ℝ}
    {n m : Type} [DecidableEq n] [Fintype n] {V : Coeff (H b) n}
    {A : Axes b o r} (E : Extension A V)
open Metric
namespace Extension

lemma minus {s z} (h : ‖Puiseux.q z‖ ≤ r s / 2) :
    (E.F s (Puiseux.q z)).val = wave E.N (-z) * (V.P (A.a s z)).val := by
  rw [E.raw _ _ h,← mul_assoc,← wave_add,neg_add_cancel,wave_zero,one_mul]


variable (good : V.Good)
include good

lemma punct {y : J.Mark} {w : ℂ} (h : ‖w‖ < r y / 2) (hw : w ≠ 0) :
    ContinuousAt (fun p => (E.F p.1 p.2).val) (y,w) := by
  obtain ⟨l,a,e⟩ := lift_q hw
  rw [← e.self_of_nhds] at h
  have l' := a.continuousAt.comp (continuous_snd.continuousAt (x := (y,w)))
  have c : ContinuousAt (fun p : J.Mark × ℂ => wave E.N (-(l p.2))) (y,w) :=
    (analytic_wave E.N _).continuousAt.comp l'.neg
  have hv : V.Sound := ⟨good.P_eq,good.pol,good.fits⟩
  have ca : ContinuousAt (fun p => A.a p.1 (l p.2)) (y,w) :=
    (A.lift y (l w) (h.trans (half_lt_self (A.pos y)))).1.comp (x := (y,w)) (f := fun p : J.Mark × ℂ => (p.1,l p.2))
      (continuousAt_fst.prodMk_nhds l')
  have ev : ∀ᶠ p : J.Mark × ℂ in 𝓝 (y,w), ‖Puiseux.q (l p.2)‖ < r p.1 / 2 :=
    (isOpen_lt ((Puiseux.continuous_q.norm.comp continuous_snd))
      ((A.cont.div_const 2).comp continuous_fst)).mem_nhds h |>
        (continuousAt_fst.prodMk_nhds l').eventually
  refine (c.mul (Units.continuous_val.continuousAt.comp (hv.cont.continuousAt.comp ca))).congr ?_
  filter_upwards [continuousAt_snd.eventually e,ev] with p e hp
  exact ((E.minus hp.le).symm.trans (congrArg (fun w => (E.F p.1 w).val) e))

lemma center_cont (y : J.Mark) :
    ContinuousAt (fun p => (E.F p.1 p.2).val) (y,0) := by
  have p : ‖(0:ℂ)‖ < r y / 2 := by have := A.pos y; rw [norm_zero]; positivity
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  let c := (E.F y 0).val
  obtain ⟨d,hr,h⟩ := nhds_basis_closedBall.mem_iff.mp <|
    (((E.hol _ _ p).continuousAt).eventually (ball_mem_nhds c (half_pos hε))).and
      ((continuous_norm.tendsto 0).eventually (gt_mem_nhds p))
  have ry : d < r y / 2 := by
    simpa [abs_of_pos hr] using (h (a := (d : ℂ)) (by simp [abs_of_pos hr])).2
  have ev : ∀ᶠ x in 𝓝 y, ∀ z ∈ sphere 0 d, (E.F x z).val ∈ ball c (ε/2) := by
    refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun z hz => ?_
    have wz := h (sphere_subset_closedBall hz)
    exact (E.punct good wz.2 (ne_of_mem_sphere hz hr.ne')).eventually (isOpen_ball.mem_nhds wz.1)
  filter_upwards [continuousAt_fst.eventually (ev.and
    (((A.cont.div_const 2).continuousAt).eventually (lt_mem_nhds ry))),
    continuousAt_snd.eventually (closedBall_mem_nhds _ hr)] with ⟨x,z⟩ ⟨ev,rx⟩ hz
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (circle_bound (f := fun w => (E.F x w).val - c)
    (fun w hw => (E.hol _ _ (hw.trans_lt rx)).differentiableAt.sub_const _)
    (fun w hw => ?_) (mem_closedBall_zero_iff.mp hz)) (half_lt_self hε)
  simpa [dist_eq_norm] using (mem_ball.mp (ev w (by simpa using hw))).le

lemma cont : Continuous (fun y => E.F y 0) := by
  open scoped Matrix.Norms.Operator in
    exact Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
      (continuous_iff_continuousAt.mpr fun y =>
        (E.center_cont good y).tendsto.comp (continuousAt_id.prodMk_nhds continuousAt_const))

end Extension
end JSP1045.Prym.Disk
#print axioms JSP1045.Prym.Disk.Extension.cont
