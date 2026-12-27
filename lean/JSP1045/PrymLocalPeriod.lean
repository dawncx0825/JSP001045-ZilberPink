import JSP1045.PrymModelFrame
import OAI.NumberTheory.Transcendence.Exponential.Siegel.MatrixAnalytic

/-! The rebased period on the punctured chart before shrinking the base. -/
noncomputable section
set_option maxHeartbeats 190000
namespace JSP1045.Prym.Lattice.Chart.Model
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems MatrixAnalytic
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients
open Filter Topology
open scoped Matrix.Norms.Operator
variable {S : Hall} {n : Type} [DecidableEq n] [Fintype n]
    {b : CurveInduction S} {V : Coeff (H b) n} (M : Model b V)

def Valid (x : (H b).Mark) := (H b).eval x (b.star.loc.ψ M.L.a) ≠ 0

lemma valid_open {x} (h : M.Valid x) : ∀ᶠ u in 𝓝 x, M.Valid u :=
  (((Sol.continuous_apply _).comp (H b).loc.continuous).continuousAt).eventually_ne h

lemma live (x) (h : M.Valid x) : IsUnit (M.period x) := by
  let φ := ((H b).eval x).comp b.star.loc.ψ
  have u : IsUnit (φ b.t) := b.star.inlet.unit.map ((H b).eval x)
  have i : IsUnit (M.L.D.map φ) := by
    rw [isUnit_iff_isUnit_det,← RingHom.mapMatrix_apply,← RingHom.map_det,M.L.det,map_mul,map_pow]
    exact (u.pow _).mul (isUnit_iff_ne_zero.mpr h)
  unfold period
  rw [isUnit_iff_isUnit_det,det_smul]
  exact ((u.pow M.L.m).inv.pow _).mul ((isUnit_iff_isUnit_det _).mp ((V.P x).isUnit.mul i))

open Classical in
def localPeriod (x : (H b).Mark) : GL n ℂ :=
  if h : M.Valid x then (M.live x h).unit else 1

lemma local_val {x} (h : M.Valid x) : (M.localPeriod x).val = M.period x := by
  rw [localPeriod,dite_eq_left h]
  rfl

lemma local_cont (hv : V.Good) {x} (h : M.Valid x) : ContinuousAt M.localPeriod x := by
  have s : V.Sound := ⟨hv.P_eq,hv.pol,hv.fits⟩
  have c (r : b.Y.A) : Continuous (fun y => (H b).eval y (b.star.loc.ψ r)) :=
    (Sol.continuous_apply _).comp (H b).loc.continuous
  have m : Continuous (fun y => M.L.D.map (((H b).eval y).comp b.star.loc.ψ)) :=
    continuous_matrix fun _ _ => c _
  have u : (H b).eval x (b.star.loc.ψ b.t) ≠ 0 :=
    (b.star.inlet.unit.map ((H b).eval x)).ne_zero
  apply Units.isOpenEmbedding_val.isEmbedding.continuousAt_iff.mpr
  have p : ContinuousAt M.period x :=
    ((c b.t).continuousAt.pow M.L.m).inv₀ (pow_ne_zero _ u) |>.smul
      (((Units.continuous_val.comp s.cont).mul m).continuousAt)
  exact p.congr ((M.valid_open h).mono fun _ k => (M.local_val k).symm)

lemma local_shift (hv : V.Good) {x y} (e : (H b).loc x = (H b).loc y)
    (hx : M.Valid x) (hy : M.Valid y) :
    (M.localPeriod y).val = (V.shift x y e).val.map (algebraMap ℚ ℂ) * (M.localPeriod x).val := by
  have eq : (H b).eval y = (H b).eval x := congrArg Sol.toRingHom e.symm
  rw [M.local_val hy,M.local_val hx,period,period,eq,hv.P_eq _ _ e,Units.val_mul,
    Matrix.mul_smul,Matrix.mul_assoc]
  rfl

end JSP1045.Prym.Lattice.Chart.Model
#print axioms JSP1045.Prym.Lattice.Chart.Model.local_cont
#print axioms JSP1045.Prym.Lattice.Chart.Model.local_shift
