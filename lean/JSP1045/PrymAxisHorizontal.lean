import JSP1045.PrymAxisLift

/-! On a moving axis, the ordinary horizontal components of a connection
give the derivative at every fixed nonzero time. -/
noncomputable section
set_option maxHeartbeats 390000
namespace JSP1045.Prym.Disk.Axes
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Analytic Matrix
open OAI.AlgebraicGeometry.ZilberPink Jacobi Transport Coefficients FlagGeneration.LogLattice
open Filter _root_.Topology Metric Lattice.Chart KaehlerDifferential
variable {S J : Hall} {b : CurveInduction S} [Fintype b.ι]
    {o : Hom J b.Y.H} {r : J.Mark → ℝ} (A : Axes b o r)
    {u : ℂ → J.Mark} {c z : ℂ}

include A
lemma room (g : ContinuousAt u c) (hz : ‖Puiseux.q z‖ < r (u c)) :
    ∀ᶠ w in 𝓝 c, ‖Puiseux.q z‖ < r (u w) :=
  (A.cont.continuousAt.comp g).eventually (lt_mem_nhds hz)

lemma side (g : Glass u c) (hz : ‖Puiseux.q z‖ < r (u c)) :
    Glass (fun w => A.a (u w) z) c := by
  have m : Etched (H := H b) (splice (ξ b) (t b)) := ⟨(star b).dx,(star b).basis⟩
  obtain ⟨p,hp,ep⟩ := m.exists_portal (A.a (u c) z)
  refine (hp.glass_iff (g := fun w => A.a (u w) z) (y := c) ep).mpr ⟨?_,?_⟩
  · exact (A.lift _ _ hz).1.comp (f := fun w => (u w,z)) (x := c) (g.cont.prodMk_nhds continuousAt_const)
  apply ContDiffAt.analyticAt
  apply contDiffAt_pi.mpr
  have ev := A.room g.cont hz
  intro i
  cases i with
  | none =>
    have an : AnalyticAt ℂ (fun _ => q z) c := analyticAt_const
    exact (an.congr (ev.mono fun _ hv => (A.fibre _ hv).2.1.symm)).contDiffAt
  | some i =>
    have an := g.hol (o.ψ (b.ξ i))
    exact (an.congr (ev.mono fun _ hv => ((A.fibre _ hv).2.2 i).symm)).contDiffAt

lemma side_tangent (g : Plot J) (hz : ‖Puiseux.q z‖ < r (g.pt 0)) (ω : Ω[(H b).A⁄ℚ]) :
    (A.side g.glass hz).tangentAt rfl 1 ω =
      ∑ i, g.hit (D ℚ J.A (o.ψ (b.ξ i))) *
        (H b).eval (A.a (g.pt 0) z) ((star b).dx.coord (some i) ω) := by
  let h := A.side g.glass hz
  have e := A.room g.cont hz
  have dt : h.tangentAt rfl 1 ((star b).dx none) = 0 := by
    rw [(star b).basis,h.tangentAt_D,fderiv_apply_one_eq_deriv]
    exact ((hasDerivAt_const 0 (q z)).congr_of_eventuallyEq (e.mono fun _ hv => (A.fibre _ hv).2.1)).deriv
  have dx (i : b.ι) : h.tangentAt rfl 1 ((star b).dx (some i)) =
      g.hit (D ℚ J.A (o.ψ (b.ξ i))) := by
    rw [(star b).basis,h.tangentAt_D,fderiv_apply_one_eq_deriv]
    exact ((g.der _).congr_of_eventuallyEq (e.mono fun _ hv => (A.fibre _ hv).2.2 i)).deriv
  conv_lhs => rw [← (star b).dx.sum_repr ω]
  rw [map_sum,Fintype.sum_option]
  simp only [LinearMap.map_smulₛₗ,dt,dx,smul_eq_mul,mul_zero,zero_add]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end JSP1045.Prym.Disk.Axes
#print axioms JSP1045.Prym.Disk.Axes.side_tangent
