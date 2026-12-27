import JSP1045.PrymDiskLimit
import JSP1045.PrymDivLogModel

/-! Extend the vertical equation known at the cusp to the entire sector
of a local analytic parameterization. -/
noncomputable section
set_option maxHeartbeats 155000
namespace JSP1045.Prym.Disk
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open OAI.AlgebraicGeometry.ZilberPink HodgeMetric Transport Coefficients FlagGeneration.LogLattice
open Set Filter _root_.Topology
open scoped Matrix.Norms.Elementwise in
private lemma of_diff {n : Type} [Fintype n] {A : ℂ → Matrix n n ℂ}
    (h : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ A z) : AnalyticAt ℂ A 0 :=
  Complex.analyticAt_iff_eventually_differentiableAt.mpr h

open scoped Matrix.Norms.Operator

lemma q_same : Puiseux.q = q := funext fun z => (q_eq_exp z).symm

lemma small {r : ℝ} (hr : 0 < r) : ∀ᶠ z in high, ‖Puiseux.q z‖ < r := by
  rw [q_same]
  exact qzero.norm.eventually (gt_mem_nhds (by simpa))

lemma analytic_q (z : ℂ) : AnalyticAt ℂ Puiseux.q z := by
  rw [q_same]
  exact Complex.analyticAt_iff_eventually_differentiableAt.mpr
    (.of_forall fun w => (dq w).differentiableAt)

variable {n : Type} [DecidableEq n] [Fintype n] {r : ℝ} {P : ℂ → GL n ℂ}
    {T : GL n ℚ} {A : ℂ → Matrix n n ℂ}

theorem promote (hr : 0 < r)
    (pol : ∀ w, ‖w‖ < r → AnalyticAt ℂ A w)
    (nil : IsNilpotent (A 0))
    (hol : ∀ z, ‖Puiseux.q z‖ < r → AnalyticAt ℂ (fun w => (P w).val) z)
    (diff : ∀ᶠ z in high, HasDerivAt (fun w => (P w).val)
      ((P z).val * (θ • A (Puiseux.q z))) z)
    (step : ∀ z, ‖Puiseux.q z‖ ≤ r → (P (z+1)).val =
      T.val.map (algebraMap ℚ ℂ) * (P z).val) : Equation P A T r := by
  refine ⟨hr,of_diff (Complex.analyticAt_iff_eventually_differentiableAt.mp (pol 0 (by simpa using hr))),nil,fun z hz => ?_,step⟩
  let U := {w | ‖Puiseux.q w‖ < r}
  let f := fun z => (P z).val
  let g := fun z => (P z).val * (θ • A (Puiseux.q z))
  have h₁ : AnalyticOnNhd ℂ (deriv f) U := fun w h => (hol w h).deriv
  have h₂ : AnalyticOnNhd ℂ g U := fun w h =>
    (hol w h).fun_mul ((analyticAt_const (v := θ)).fun_smul ((pol _ h).comp (analytic_q w)))
  obtain ⟨w,hw,e⟩ := ((small hr).and (high_nhds diff)).exists
  have eq := h₁.eqOn_of_preconnected_of_eventuallyEq h₂ (q_convex hr).isPreconnected
    (show w ∈ U from hw) (e.mono fun _ h => h.deriv)
  exact (hol z hz).differentiableAt.hasDerivAt.congr_deriv (eq hz)

end JSP1045.Prym.Disk
#print axioms JSP1045.Prym.Disk.promote
