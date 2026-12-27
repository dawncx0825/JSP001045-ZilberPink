import JSP1045.PrymDiskSeat
import JSP1045.PrymDiskPromote

/-! The local lifts are vertical logarithmic lines. Their holomorphic
coordinates and deck shift are controlled at every point of the sector. -/
noncomputable section
set_option maxHeartbeats 240000
namespace JSP1045.Prym.Disk.Coordinates
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Analytic Matrix
open OAI.AlgebraicGeometry.ZilberPink Jacobi Transport Coefficients FlagGeneration.LogLattice
open Filter _root_.Topology Metric Lattice.Chart
variable {S : Hall} {b : CurveInduction S} [Fintype b.ι]
    {y : b.Y.Pt} {c : b.Y.A} {D : Coordinates b y c}
    {a : D.W → ℂ → (H b).Mark} (h : D.Lifts a)

lemma raw (w : D.W) (r : b.Y.A) {z : ℂ} (hz : ‖z‖ < D.δ) :
    AnalyticAt ℂ (fun u => D.point w u r) z := by
  have hc : HolAt (fun u : ℂ => (w.val,u)) z := regAt_const.prodMk regAt_id
  exact ((Sol.regAt_apply _ r).comp
    ((D.hol _ w.prop _ (mem_ball_zero_iff.mpr hz)).comp hc)).analyticAt

include h

lemma Lifts.fibre (w : D.W) {z : ℂ} (hz : ‖Puiseux.q z‖ < D.δ) :
    ContinuousAt (a w) z ∧ (H b).eval (a w z) (t b) = q z ∧
    ∀ i, (H b).eval (a w z) (ξ b i) = w.val i := by
  obtain ⟨ct,eq⟩ := h w z hz
  have m (s : b.Y.A) : (H b).eval (a w z) (b.star.loc.ψ s) = D.point w (Puiseux.q z) s :=
    DFunLike.congr_fun eq s
  exact ⟨ct.comp (continuousAt_const.prodMk_nhds continuousAt_id),
    (m _).trans ((D.time_eq w hz).trans (congrFun q_same _)),
    fun i => (m _).trans (D.base_eq w hz i)⟩

lemma Lifts.line (w : D.W) : Line b (a w) := by
  filter_upwards [small D.pos] with z hz
  have u := h.fibre w hz
  refine ⟨u.1,u.2.1,fun i => ?_⟩
  filter_upwards [(Puiseux.continuous_q.norm.tendsto z).eventually (gt_mem_nhds hz)]
    with v hv using ((h.fibre w hv).2.2 i).trans (u.2.2 i).symm

lemma Lifts.glass (w : D.W) {z : ℂ} (hz : ‖Puiseux.q z‖ < D.δ) : Glass (a w) z := by
  have m : Etched (H := H b) (splice (ξ b) (t b)) := ⟨(star b).dx,(star b).basis⟩
  obtain ⟨p,hp,ep⟩ := m.exists_portal (a w z)
  refine (hp.glass_iff ep).mpr ⟨(h.fibre w hz).1,?_⟩
  apply ContDiffAt.analyticAt
  apply contDiffAt_pi.mpr
  have ev := (Puiseux.continuous_q.norm.tendsto z).eventually (gt_mem_nhds hz)
  intro i
  cases i with
  | none =>
    have an : AnalyticAt ℂ q z := q_same ▸ analytic_q z
    exact (an.congr (ev.mono fun _ hv => (h.fibre w hv).2.1.symm)).contDiffAt
  | some i =>
    have an : AnalyticAt ℂ (fun _ : ℂ => w.val i) z := analyticAt_const
    exact (an.congr (ev.mono fun _ hv => ((h.fibre w hv).2.2 i).symm)).contDiffAt

lemma Lifts.step (w : D.W) (z : ℂ) (hz : ‖Puiseux.q z‖ < D.δ) :
    (H b).loc (a w z) = (H b).loc (a w (z+1)) := by
  apply b.star.inj
  rw [(h w z hz).2,(h w (z+1) (by rwa [Puiseux.q_add_one])).2,Puiseux.q_add_one]

end JSP1045.Prym.Disk.Coordinates
#print axioms JSP1045.Prym.Disk.Coordinates.Lifts.glass
