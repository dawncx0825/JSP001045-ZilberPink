import JSP1045.PrymModelLimit

/-! Recover the original Hodge flag at every valid mark, and the
genuine meridian of the coefficient system from the rebased ODE. -/
noncomputable section
set_option maxHeartbeats 310000
namespace JSP1045.Prym.Lattice.Chart.Model
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix Groups
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients HodgeMetric Transport
open Filter _root_.Topology Set Disk Disk.Coordinates MumfordTate.Spec IteratedPeriods
open scoped Matrix.Norms.Elementwise
local notation "η" => algebraMap ℚ ℂ
variable {S : Hall} {n : Type} [DecidableEq n] [Fintype n]
    {b : CurveInduction S} {V : Coeff (H b) n} (M : Model b V)

lemma local_flag {x : (H b).Mark} (e : M.Valid x) :
    V.flag x = push (M.localPeriod x).val (standardFiltration V.grade) := by
  let φ := ((H b).eval x).comp b.star.loc.ψ
  let D := (φ b.t ^ M.L.m)⁻¹ • M.L.D.map φ
  have h : (M.localPeriod x).val = (V.P x).val * D := by
    rw [M.local_val e,period]
    unfold D
    rw [Matrix.mul_smul]
  have u : IsUnit D := by
    have k := (V.P x)⁻¹.isUnit.mul (M.localPeriod x).isUnit
    rwa [h,← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul] at k
  have d : ShiftGE V.grade V.grade 0 D := by
    intro i j a
    change _ * φ (M.L.D i j) = 0
    rw [M.L.shift a,map_zero,mul_zero]
  rw [h,push_mul,push_standardFiltration_of_shiftGE u d]
  rfl

variable [Fintype b.ι] {y : b.Y.Pt} {D : Coordinates b y M.L.a}
    {a : D.W → ℂ → (H b).Mark} (ha : D.Lifts a) {T : GL n ℚ}

include ha in
theorem meridian (good : V.Good)
    (p : Patch (fun w z => M.localPeriod (a w z))
      (fun w z => M.residue (D.point w z)) T (D.δ / 2)) (w : D.W) :
    Meridian V.toArithmeticSystem (a w) (GeneralLinearGroup.map η T) := by
  refine ⟨(small D.pos).mono fun z hz => (ha.fibre w hz).1,?_⟩
  filter_upwards [small (half_pos D.pos)] with z hz
  have u := hz.trans (half_lt_self D.pos)
  have e := ha.step w z u
  refine ⟨e,Units.ext ?_⟩
  apply (M.localPeriod (a w z)).isUnit.mul_right_cancel
  exact (M.local_shift good e (M.ok D ha w u)
    (M.ok D ha w (by rwa [Puiseux.q_add_one]))).symm.trans ((p.ode w).step z hz.le)

end JSP1045.Prym.Lattice.Chart.Model
#print axioms JSP1045.Prym.Lattice.Chart.Model.local_flag
#print axioms JSP1045.Prym.Lattice.Chart.Model.meridian
