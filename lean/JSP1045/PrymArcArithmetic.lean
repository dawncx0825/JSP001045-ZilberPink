import JSP1045.PrymArcRow
import JSP1045.PrymArcFormula

/-! To prove the arithmetic transport identity between two boundary
points it suffices to choose one convenient ray at each end. -/
noncomputable section
set_option maxHeartbeats 290000
namespace JSP1045.Prym.Bank.ImageAt
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart Filter _root_.Topology
open scoped unitInterval
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]
variable [Current] {S J : Hall} {b : CurveInduction S} {o : Hom J b.Y.H}
    {z : o.ψ b.t = 0} {x y : J.Pt}
    {n m : Type} [DecidableEq n] [Fintype n] [Fintype m] {V : Coeff (H b) n}
    (eq : ∀ s t e, V.P t = GeneralLinearGroup.map η (V.shift s t e) * V.P s)
    {A B : Matrix m n ℂ} (R : ImageAt b (o.pt x) V A) (T : ImageAt b (o.pt y) V B)

include eq

theorem swap (v w : Arc b o z x) :
    (R.row w).map ρ * (V.tr _ _ (v.up w (.refl _))).val = (R.row v).map ρ := by
  rw [v.formula w V eq R.faces R.nil]
  change (R.β * (R.faces.mark w.approach).val).map ρ *
    ((R.faces.mark w.approach)⁻¹ * R.faces.mark v.approach).val.map ρ = _
  rw [← Matrix.map_mul,Matrix.mul_assoc,← Units.val_mul,mul_inv_cancel_left]
  rfl

theorem move (v v' : Arc b o z x) (w w' : Arc b o z y)
    (q : J.Route x y) (M : Matrix m m ℚ_[2])
    (e : M * (R.row v).map ρ = (T.row w).map ρ * (V.tr _ _ (v.up w q)).val) :
    M * (R.row v').map ρ = (T.row w').map ρ * (V.tr _ _ (v'.up w' q)).val := by
  have d := v'.tr_trans v V.toArithmeticSystem w (.refl _) q
  have k := v'.tr_trans w' V.toArithmeticSystem w q (.refl _)
  rw [Site.FPath.refl_trans] at d
  rw [Site.FPath.trans_refl] at k
  rw [← R.swap eq v' v,← Matrix.mul_assoc,e,Matrix.mul_assoc,← Units.val_mul,
    ← d,k,Units.val_mul,← Matrix.mul_assoc,T.swap eq w' w]

end JSP1045.Prym.Bank.ImageAt
#print axioms JSP1045.Prym.Bank.ImageAt.move
