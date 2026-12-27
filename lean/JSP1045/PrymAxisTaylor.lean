import JSP1045.PrymAxisDerivative

/-! Algebraic extraction at time zero for any linear combination of
horizontal connection coefficients. Individual summands may have poles. -/
noncomputable section
set_option maxHeartbeats 340000
namespace JSP1045.Prym.Disk
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Analytic Matrix
open OAI.AlgebraicGeometry.ZilberPink Jacobi Transport Coefficients FlagGeneration.LogLattice
open Filter _root_.Topology Metric Lattice.Chart KaehlerDifferential
variable {S : Hall} {b : CurveInduction S} [Fintype b.ι] {x : b.Y.Pt}

def coefficient (b : CurveInduction S) : ℕ → b.Y.A → b.Y.A
  | 0, u => u
  | k+1, u => algebraMap ℚ b.Y.A (k+1:ℚ)⁻¹ * coefficient b k (partialTime b u)

def numer (b : CurveInduction S) [Fintype b.ι] (x : b.Y.Pt) (a : b.ι → ℂ)
    (u : b.ι → b.Y.A) (w : ℂ) := ∑ i, a i * axis b x w (u i)

theorem specialize (t : x b.t = 0) (a : b.ι → ℂ) (k : ℕ) (u : b.ι → b.Y.A) {c : ℂ}
    (h : Tendsto (fun w => numer b x a u w / w^k) (𝓝[≠] 0) (𝓝 c)) :
    ∑ i, a i * x (coefficient b k (u i)) = c := by
  induction k generalizing u c with
  | zero =>
    have hc : ContinuousAt (numer b x a u) 0 :=
      (show AnalyticAt ℂ (numer b x a u) 0 from Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (axis_hol t (u i))).continuousAt
    simp only [pow_zero,div_one] at h
    simpa only [numer,axis_zero,coefficient] using
      tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) h
  | succ k ih =>
    have an : AnalyticAt ℂ (numer b x a u) 0 :=
      Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (axis_hol t (u i))
    let v := partialTime b ∘ u
    have eq : deriv (numer b x a u) =ᶠ[𝓝 0] numer b x a v := by
      have dv : ∀ᶠ z in 𝓝 (0:ℂ), ∀ i, HasDerivAt (fun w => axis b x w (u i)) (axis b x z (v i)) z :=
        eventually_all.mpr fun i => ((axis_hol t (u i)).eventually_analyticAt.and
          (axis_derivative t (u i))).mono fun _ hz => hz.1.differentiableAt.hasDerivAt.congr_deriv hz.2
      filter_upwards [dv] with z hz
      exact (HasDerivAt.fun_sum fun i _ => (hz i).const_mul (a i)).deriv
    have r := ih v ((quotient_step an h).congr'
      ((eq.filter_mono nhdsWithin_le_nhds).mono fun z e => congrArg (· / z^k) e))
    rw [← inv_mul_cancel_left₀ (show (k+1:ℂ) ≠ 0 by exact_mod_cast Nat.succ_ne_zero k) c,← r,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change a i * x.toRingHom (coefficient b (k+1) (u i)) =
      (k+1:ℂ)⁻¹ * (a i * x.toRingHom (coefficient b k (partialTime b (u i))))
    rw [coefficient,map_mul,RingHom.map_rat_algebraMap]
    norm_num
    ring

end JSP1045.Prym.Disk
#print axioms JSP1045.Prym.Disk.specialize
