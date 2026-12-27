import JSP1045.PrymTensorFrame
import JSP1045.PrymTensorLimit

/-! A global equivariant period for the local computation. Off the
invertibility locus it is the original period. No good-variation claim
is made there. On the radial chart it is exactly the basis change. -/
noncomputable section
set_option maxHeartbeats 330000
namespace JSP1045.Prym.Lattice.Chart.Model
open Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients
open scoped Kronecker
local notation "η" => algebraMap ℚ ℂ
variable {S : Hall} {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    {b : CurveInduction S} {V : Coeff (H b) n} (R : Model b V)
    (W : Coeff (H b) m)

open Classical in
def localCoeff : Coeff (H b) n :=
  { V with P := fun s => if R.Valid s then R.localPeriod s else V.P s }

lemma eq_valid {s} (e : R.Valid s) : R.localCoeff.P s = R.localPeriod s := ite_eq_left e

lemma local_equiv (g : V.Good) (s t) (e : (H b).loc s = (H b).loc t) :
    R.localCoeff.P t = GeneralLinearGroup.map η (V.shift s t e) * R.localCoeff.P s := by
  have a : R.Valid s ↔ R.Valid t := by unfold Valid Hall.eval; rw [e]
  by_cases h : R.Valid s
  · rw [R.eq_valid h,R.eq_valid (a.mp h)]
    exact Units.ext (R.local_shift g e h (a.mp h))
  have k : ¬R.Valid t := mt a.mpr h
  simpa only [localCoeff,ite_eq_right h,ite_eq_right k] using g.P_eq s t e

def pair := (R.localCoeff.tensor W).plus

lemma pair_equiv (g : V.Good) (w : W.Good) (s t) (e : (H b).loc s = (H b).loc t) :
    (R.pair W).P t = GeneralLinearGroup.map η ((R.pair W).shift s t e) * (R.pair W).P s := by
  apply Units.ext
  rw [pair,Units.val_mul,Coeff.plus_P_val,Coeff.plus_P_val,Coeff.plus_shift,
    Coeff.tensor_P,Coeff.tensor_P,R.local_equiv g s t e,w.P_eq s t e,Matrix.mul_smul]
  change tatePeriod⁻¹ • _ = tatePeriod⁻¹ •
    ((GeneralLinearGroup.map η (glTens (V.shift s t e,W.shift s t e))).val * _)
  rw [map_glTens,glTens_val,glTens_val,glTens_val,Units.val_mul,Units.val_mul,mul_kronecker_mul]

lemma pair_valid {s} (e : R.Valid s) : ((R.pair W).P s).val =
    tatePeriod⁻¹ • (R.period s ⊗ₖ (W.P s).val) := by
  rw [pair,Coeff.plus_P_val,Coeff.tensor_P,R.eq_valid e,glTens_val,R.local_val e]

end JSP1045.Prym.Lattice.Chart.Model
#print axioms JSP1045.Prym.Lattice.Chart.Model.pair_equiv
