import JSP1045.PrymArcFormula
import JSP1045.PrymArcTurn
import JSP1045.PrymTurnWeight

/-! In the common limiting frame positive tangential inertia acts by
exp(-N). The input matrix T in Link.turn is allowed to be arbitrary. -/
noncomputable section
set_option maxHeartbeats 330000
namespace JSP1045.Prym.Bank.Arc
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart Filter _root_.Topology Set
open scoped unitInterval Matrix.Norms.Elementwise
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]
variable [Current] {S J : Hall} {b : CurveInduction S} {o : Hom J b.Y.H}
    {z : o.ψ b.t = 0} {x : J.Pt} (v : Arc b o z x)
    {n m : Type} [DecidableEq n] [Fintype n] [Fintype m]
    {N : Matrix n n ℂ} {C : GL n ℂ} (V : Coeff (H b) n)
    (eq : ∀ s t e, V.P t = GeneralLinearGroup.map η (V.shift s t e) * V.P s)
    (h : FaceLimit b (o.pt x) V.P N C) (nil : IsNilpotent N)
include eq nil

theorem inertia_exp (T : Matrix n n ℚ) (t : (V.tr _ _ v.inertia).val = T.map ρ) :
    (h.mark v.approach).val.map η * T.map η =
      NormedSpace.exp (-N) * (h.mark v.approach).val.map η := by
  have f := v.formula v.once V eq h nil
  have a : ((h.mark v.once.approach)⁻¹ * h.mark v.approach).val = T :=
    Matrix.map_injective (algebraMap ℚ ℚ_[2]).injective ((congrArg Units.val f).symm.trans t)
  have e := congrArg (GeneralLinearGroup.map η)
    (mul_inv_cancel_left (h.mark v.once.approach) (h.mark v.approach))
  rw [map_mul,v.turn_mark h nil,mul_assoc] at e
  have k := congrArg Units.val (eq_inv_mul_iff_mul_eq.mpr e)
  rw [Units.val_mul,Units.val_mul] at k
  rw [← a]
  change _ = (waveUnit N 1)⁻¹.val * _ at k
  rw [← waveUnit_neg] at k
  have p : (waveUnit N (-1)).val = NormedSpace.exp (-N) := by
    change wave N (-1) = _
    rw [wave,neg_one_smul]
  rw [p] at k
  exact k

theorem inertia_weight (β : Matrix m n ℚ) (kill : β.map η * N = 0)
    (W : ℤ → Submodule ℂ (m → ℂ))
    (hom : ∀ a, (MumfordTate.Spec.mw N a).map (β.map η).mulVecLin ≤ W a)
    (T : Matrix n n ℚ) (t : (V.tr _ _ v.inertia).val = T.map ρ) :
    β * (h.mark v.approach).val * T = β * (h.mark v.approach).val ∧
      ∀ k : ℕ, (LinearMap.ker ((T.map η - 1)^k).mulVecLin).map
        ((β * (h.mark v.approach).val).map η).mulVecLin ≤ W ((k:ℤ)-1) :=
  turn_weight nil β kill W hom _ T (v.inertia_exp V eq h nil T t)

end JSP1045.Prym.Bank.Arc
#print axioms JSP1045.Prym.Bank.Arc.inertia_weight
