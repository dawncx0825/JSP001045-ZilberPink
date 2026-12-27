import JSP1045.PrymLocalAnalytic

/-! Verification of the local differential equation and the simultaneous
logarithmic extension on the open chart of the residual determinant. -/
noncomputable section
set_option maxHeartbeats 230000
namespace JSP1045.Prym.Lattice.Chart.Model
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Transport FlagGeneration.LogLattice
open Filter _root_.Topology Disk
open scoped Matrix.Norms.Operator
variable {S : Hall} {n : Type} [DecidableEq n] [Fintype n]
    {b : CurveInduction S} {V : Coeff (H b) n} (M : Model b V) [Fintype b.ι]
    {y : b.Y.Pt} (D : Coordinates b y M.L.a)
    {a : D.W → ℂ → (H b).Mark} (h : D.Lifts a)

include h

lemma ok (w : D.W) {z : ℂ} (hz : ‖Puiseux.q z‖ < D.δ) : M.Valid (a w z) :=
  (DFunLike.congr_fun (h w z hz).2 M.L.a).trans_ne (D.nonzero w hz)

lemma at_cusp (good : V.Good) (w : D.W) :
    ∀ᶠ z in high, HasDerivAt (fun u => (M.localPeriod (a w u)).val)
      ((M.localPeriod (a w z)).val * (θ • M.residue (D.point w (Puiseux.q z)))) z := by
  have v := M.vertical good (h.line w) ((small D.pos).mono fun _ hz => M.ok D h w hz)
  filter_upwards [v,high_nhds (small D.pos)] with z vz ev
  rw [← (h w z ev.self_of_nhds).2,M.local_val (M.ok D h _ ev.self_of_nhds)]
  exact vz.congr_of_eventuallyEq (ev.mono fun _ hu => M.local_val (M.ok D h _ hu))

theorem patch (good : V.Good) :
    ∃ T : GL n ℚ, Patch (fun w z => M.localPeriod (a w z))
      (fun w z => M.residue (D.point w z)) T (D.δ / 2) := by
  obtain ⟨T,t⟩ := common_turn D.pos V good a (fun x z hz => (h x z hz).1) h.step
  have lt := half_lt_self D.pos
  refine ⟨T,fun w => ?_,fun w z hz =>
    (M.local_cont good (M.ok D h w (hz.trans lt))).tendsto.comp (h w z (hz.trans lt)).1⟩
  refine promote (half_pos D.pos) (fun u hu => M.residue_hol D w (hu.trans lt))
    (M.nil _ (D.time_eq w (by simpa using D.pos : ‖(0:ℂ)‖ < D.δ)))
    (fun z hz => M.local_hol good (h.glass w (hz.trans lt)) (M.ok D h w (hz.trans lt)))
    (M.at_cusp D h good w) ?_
  intro z hz
  have u := hz.trans_lt lt
  have e := h.step w z u
  have eq : (V.shift _ _ e).val.map (algebraMap ℚ ℂ) = T.val.map (algebraMap ℚ ℂ) := by
    apply (V.P (a w z)).isUnit.mul_right_cancel
    exact (congrArg Units.val (good.P_eq _ _ e)).symm.trans (t w z u)
  exact (M.local_shift good e (M.ok D h w u)
    (M.ok D h w (by rwa [Puiseux.q_add_one]))).trans (congrArg (· * _) eq)

end JSP1045.Prym.Lattice.Chart.Model
#print axioms JSP1045.Prym.Lattice.Chart.Model.patch
