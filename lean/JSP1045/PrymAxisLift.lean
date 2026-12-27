import JSP1045.PrymUniformLift
import JSP1045.PrymUniformAxis
import JSP1045.PrymTailChart
import JSP1045.PrymDiskLine

/-! A coherent logarithmic lift as the radius varies with the mark. -/
noncomputable section
set_option maxHeartbeats 550000
namespace JSP1045.Prym.Disk
open Coordinates
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Analytic Matrix
open OAI.AlgebraicGeometry.ZilberPink Jacobi Transport Coefficients FlagGeneration.LogLattice
open Filter _root_.Topology Metric Lattice.Chart
variable {S J : Hall} {b : CurveInduction S} [Fintype b.ι]
    {o : Hom J b.Y.H} {r : J.Mark → ℝ}

structure Axes (b : CurveInduction S) [Fintype b.ι] (o : Hom J b.Y.H) (r : J.Mark → ℝ) where
  zero : o.ψ b.t = 0
  cont : Continuous r
  pos : ∀ s, 0 < r s
  ok : ∀ s z, ‖z‖ < r s → domain b (o.pt (J.loc s)) z
  a : J.Mark → ℂ → (H b).Mark
  lift : ∀ s z, ‖Puiseux.q z‖ < r s → ContinuousAt (Function.uncurry a) (s,z) ∧
    wet b (a s z) = axis b (o.pt (J.loc s)) (Puiseux.q z)

theorem axes (z : o.ψ b.t = 0) (c : Continuous r) (p : ∀ s, 0 < r s)
    (ok : ∀ s v, ‖v‖ < r s → domain b (o.pt (J.loc s)) v) :
    Nonempty (Axes b o r) := by
  let q : J.Mark × ℂ → b.Y.Pt := fun u => axis b (o.pt (J.loc u.1)) (Puiseux.q u.2)
  let g := Function.invFun b.star.loc.pt ∘ q
  have eq (u) (hu : u ∈ Uniform.sector r) : b.star.loc.pt (g u) = q u := by
    apply Function.invFun_eq
    change q u ∈ Set.range b.star.loc.pt
    rw [b.star.range_pt]
    have t : o.pt (J.loc u.1) b.t = 0 := by change J.loc u.1 (o.ψ b.t) = 0;rw [z,map_zero]
    exact (axis_time b (ok _ _ hu) t).trans_ne (Puiseux.q_ne _)
  have ct (u) (hu : u ∈ Uniform.sector r) : ContinuousAt g u := by
    apply b.star.openImm.isOpenEmbedding.isEmbedding.continuousAt_iff.mpr
    have hj : Continuous (fun v : J.Mark × ℂ => (o.pt (J.loc v.1),Puiseux.q v.2)) :=
      (o.pt.continuous.comp (J.loc.continuous.comp continuous_fst)).prodMk
        (Puiseux.continuous_q.comp continuous_snd)
    have hp : ContinuousAt q u := (axis_cont b (ok u.1 (Puiseux.q u.2) hu)).comp (f := fun v : J.Mark × ℂ => (o.pt (J.loc v.1), Puiseux.q v.2)) hj.continuousAt
    exact hp.congr (((Uniform.open_sector c).eventually_mem hu).mono fun x hx => (eq x hx).symm)
  obtain ⟨a,ha⟩ := Uniform.lift_sector (H := H b) c p g ct
  refine ⟨⟨z,c,p,ok,a,fun s w h => ⟨(ha _ _ h).1,?_⟩⟩⟩
  unfold wet
  rw [(ha _ _ h).2]
  exact eq (s,w) h

namespace Axes
variable (A : Axes b o r)

lemma fibre (s : J.Mark) {z : ℂ} (hz : ‖Puiseux.q z‖ < r s) :
    ContinuousAt (A.a s) z ∧ (H b).eval (A.a s z) (t b) = q z ∧
    ∀ i, (H b).eval (A.a s z) (ξ b i) = o.pt (J.loc s) (b.ξ i) := by
  obtain ⟨ct,eq⟩ := A.lift s z hz
  have m (w : b.Y.A) : (H b).eval (A.a s z) (b.star.loc.ψ w) =
      axis b (o.pt (J.loc s)) (Puiseux.q z) w := DFunLike.congr_fun eq w
  have u : o.pt (J.loc s) b.t = 0 := by change J.loc s (o.ψ b.t) = 0;rw [A.zero,map_zero]
  exact ⟨ct.comp (continuousAt_const.prodMk_nhds continuousAt_id),
    (m _).trans ((axis_time b (A.ok _ _ hz) u).trans (congrFun q_same _)),
    fun i => (m _).trans (congrFun (axis_base b (A.ok _ _ hz)) i)⟩

lemma glass (w : J.Mark) {z : ℂ} (hz : ‖Puiseux.q z‖ < r w) : Glass (A.a w) z := by
  have m : Etched (H := H b) (splice (ξ b) (t b)) := ⟨(star b).dx,(star b).basis⟩
  obtain ⟨p,hp,ep⟩ := m.exists_portal (A.a w z)
  refine (hp.glass_iff ep).mpr ⟨(A.fibre w hz).1,?_⟩
  apply ContDiffAt.analyticAt
  apply contDiffAt_pi.mpr
  have ev := (Puiseux.continuous_q.norm.tendsto z).eventually (gt_mem_nhds hz)
  intro i
  cases i with
  | none =>
    have an : AnalyticAt ℂ q z := q_same ▸ analytic_q z
    exact (an.congr (ev.mono fun _ hv => (A.fibre w hv).2.1.symm)).contDiffAt
  | some i =>
    have an : AnalyticAt ℂ (fun _ : ℂ => o.pt (J.loc w) (b.ξ i)) z := analyticAt_const
    exact (an.congr (ev.mono fun _ hv => ((A.fibre w hv).2.2 i).symm)).contDiffAt

lemma step (w : J.Mark) (z : ℂ) (hz : ‖Puiseux.q z‖ < r w) :
    (H b).loc (A.a w z) = (H b).loc (A.a w (z+1)) := by
  apply b.star.inj
  change wet b (A.a w z) = wet b (A.a w (z+1))
  rw [(A.lift w z hz).2,(A.lift w (z+1) (by rwa [Puiseux.q_add_one])).2,Puiseux.q_add_one]

end Axes
end JSP1045.Prym.Disk
#print axioms JSP1045.Prym.Disk.axes
#print axioms JSP1045.Prym.Disk.Axes.glass
