import JSP1045.PrymDiskChart
import JSP1045.PrymDiskLift

/-! Simultaneous logarithmic lift on an actual local chart. -/
noncomputable section
set_option maxHeartbeats 230000
namespace JSP1045.Prym.Disk.Coordinates
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Analytic Matrix
open OAI.AlgebraicGeometry.ZilberPink Jacobi Transport Coefficients
open Filter _root_.Topology Metric Lattice.Chart
variable {S : Hall} {b : CurveInduction S} [Fintype b.ι]
    {y : b.Y.Pt} {c : b.Y.A} (D : Coordinates b y c)

abbrev W := ball (other b y) D.δ

instance : SimplyConnectedSpace D.W := by
  have := (convex_ball (other b y) D.δ).contractibleSpace
    ⟨_,mem_ball_self D.pos⟩
  infer_instance

instance : LocallyPathConnectedSpace D.W :=
  isOpen_ball.locallyPathConnectedSpace

def point (w : D.W) (z : ℂ) := D.F (w.val,z)

lemma time_eq (w : D.W) {z : ℂ} (hz : ‖z‖ < D.δ) :
    D.point w z b.t = z := D.time _ w.prop _ (mem_ball_zero_iff.mpr hz)

lemma base_eq (w : D.W) {z : ℂ} (hz : ‖z‖ < D.δ) (i : b.ι) :
    D.point w z (b.ξ i) = w.val i :=
  congrFun (D.base _ w.prop _ (mem_ball_zero_iff.mpr hz)) i

lemma nonzero (w : D.W) {z : ℂ} (hz : ‖z‖ < D.δ) :
    D.point w z c ≠ 0 := D.unit _ w.prop _ (mem_ball_zero_iff.mpr hz)

def Lifts (a : D.W → ℂ → (H b).Mark) : Prop :=
  ∀ w z, ‖Puiseux.q z‖ < D.δ →
    ContinuousAt (Function.uncurry a) (w,z) ∧
    b.star.loc.pt ((H b).loc (a w z)) = D.point w (Puiseux.q z)

theorem lift : ∃ a, D.Lifts a := by
  let p : D.W × ℂ → b.Y.Pt := fun u => D.point u.1 (Puiseux.q u.2)
  let g := Function.invFun b.star.loc.pt ∘ p
  have eq (u) (hu : u ∈ sector D.W D.δ) : b.star.loc.pt (g u) = p u := by
    apply Function.invFun_eq
    change p u ∈ Set.range b.star.loc.pt
    rw [b.star.range_pt]
    exact (D.time_eq u.1 hu).trans_ne (Puiseux.q_ne _)
  have ct (u) (hu : u ∈ sector D.W D.δ) : ContinuousAt g u := by
    apply b.star.openImm.isOpenEmbedding.isEmbedding.continuousAt_iff.mpr
    have hj : ContinuousAt (fun v : D.W × ℂ => (v.1.val,Puiseux.q v.2)) u :=
      ((continuous_subtype_val.comp continuous_fst).prodMk (Puiseux.continuous_q.comp continuous_snd)).continuousAt
    have hp : ContinuousAt p u :=
      (D.hol _ u.1.prop _ (mem_ball_zero_iff.mpr hu)).continuousAt.tendsto.comp hj
    exact hp.congr ((open_sector.eventually_mem hu).mono fun x hx => (eq x hx).symm)
  obtain ⟨a,ha⟩ := lift_sector (H := H b) D.pos g ct
  exact ⟨a,fun w z hz => ⟨(ha w z hz).1,
    (congrArg b.star.loc.pt (ha w z hz).2).trans (eq _ hz)⟩⟩

end JSP1045.Prym.Disk.Coordinates
#print axioms JSP1045.Prym.Disk.Coordinates.lift
