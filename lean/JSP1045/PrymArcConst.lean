import JSP1045.PrymArcMove
import JSP1045.PrymArcTurn
import JSP1045.PrymArcFormula
import JSP1045.PrymArcRow

/-! Identical geometric continuation for both branches implies equality
of arithmetic inertia. Consequently every comparison row in such a
family kills the logarithm in the same reference frame. -/
noncomputable section
set_option maxHeartbeats 350000
namespace JSP1045.Prym.Bank
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart Filter _root_.Topology FlagGeneration.CurveDetection
open scoped unitInterval Matrix.Norms.Elementwise
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]
variable [Current] {S J : Hall} {b : CurveInduction S} {o : Hom J b.Y.H}
    {z : o.ψ b.t = 0} {x y : J.Pt}
    {n m : Type} [DecidableEq n] [Fintype n] {V : Coeff (H b) n}
    (v : Arc b o z x) (w : Arc b o z y)

theorem Arc.same_inertia (p : J.Route x y)
    (e : V.tr _ _ (v.up w p) = 1) (e' : V.tr _ _ (v.once.up w.once p) = 1) :
    V.tr _ _ v.inertia = V.tr _ _ w.inertia := by
  have a := v.tr_trans v.once V.toArithmeticSystem w.once (.refl _) p
  have d := v.tr_trans w V.toArithmeticSystem w.once p (.refl _)
  rw [Site.FPath.refl_trans,e',one_mul] at a
  rw [Site.FPath.trans_refl,e,mul_one] at d
  exact a.symm.trans d

namespace ImageAt
variable {A B : Matrix m n ℂ} (R : ImageAt b (o.pt x) V A) (T : ImageAt b (o.pt y) V B)
    (eq : ∀ s t e, V.P t = GeneralLinearGroup.map η (V.shift s t e) * V.P s)

include eq in
theorem fixed :
    (R.row v).map ρ * (V.tr _ _ v.inertia).val = (R.row v).map ρ := by
  have q : R.row v.once = R.row v := R.unique v.once _ (R.cmp v)
  have t : V.tr _ _ v.inertia = GeneralLinearGroup.map ρ
      ((R.faces.mark v.once.approach)⁻¹ * R.faces.mark v.approach) :=
    v.formula v.once V eq R.faces R.nil
  rw [t]
  change (R.row v).map ρ *
    ((R.faces.mark v.once.approach)⁻¹ * R.faces.mark v.approach).val.map ρ = _
  rw [← Matrix.map_mul,← q]
  unfold row
  rw [Matrix.mul_assoc,← Units.val_mul,mul_inv_cancel_left]
  exact congrArg (fun u : Matrix m n ℚ => u.map ρ) q.symm

include eq in
theorem common_kill (u : V.tr _ _ v.inertia = V.tr _ _ w.inertia) :
    (T.row w).map η * (GeneralLinearGroup.map η (R.faces.mark v.approach))⁻¹.val * R.N = 0 := by
  have f := T.fixed w eq
  rw [← u] at f
  have t : V.tr _ _ v.inertia = GeneralLinearGroup.map ρ
      ((R.faces.mark v.once.approach)⁻¹ * R.faces.mark v.approach) :=
    v.formula v.once V eq R.faces R.nil
  rw [t] at f
  let M := (R.faces.mark v.once.approach)⁻¹ * R.faces.mark v.approach
  have e : T.row w * M.val = T.row w := by
    apply Matrix.map_injective (algebraMap ℚ ℚ_[2]).injective
    beta_reduce
    rw [Matrix.map_mul]
    exact f
  have k : (T.row w).map η * (GeneralLinearGroup.map η M).val = (T.row w).map η :=
    by
      change (T.row w).map η * M.val.map η = _
      rw [← Matrix.map_mul,e]
  unfold M at k
  rw [map_mul,map_inv,v.turn_mark R.faces R.nil,_root_.mul_inv_rev,← waveUnit_neg,
    Units.val_mul,Units.val_mul,← Matrix.mul_assoc,← Matrix.mul_assoc] at k
  have l := congrArg (· * (GeneralLinearGroup.map η (R.faces.mark v.approach))⁻¹.val) k
  rw [Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one] at l
  have p : (waveUnit R.N (-1)).val = NormedSpace.exp (-R.N) := by
    change wave R.N (-1) = _
    rw [wave,neg_one_smul]
  rw [p,exp_fixed_iff R.nil.neg,Matrix.mul_neg,neg_eq_zero] at l
  exact l

end ImageAt
end JSP1045.Prym.Bank
#print axioms JSP1045.Prym.Bank.ImageAt.common_kill
