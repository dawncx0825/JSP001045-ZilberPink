import JSP1045.PrymDivLogModel
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.BasisChange
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Pullback

/-! Realization of the logarithmic model by an actual filtered coefficient
basis change on any punctured chart where the residual determinant is a unit. -/
noncomputable section
set_option maxHeartbeats 180000
namespace JSP1045.Prym.Lattice.Chart.Model
open Matrix
open OAI.NumberTheory.Transcendence OAI.AlgebraicGeometry.ZilberPink
open PeriodBounds MarkedSystems Coefficients FlagGeneration.LogLattice Jacobi

variable {S T : Hall} {n : Type} [DecidableEq n] [Fintype n]
    {b : CurveInduction S} {V : Coeff (H b) n} (M : Model b V)
    (f : Pass T (H b))

theorem frame (ha : IsUnit (f.ψ (b.star.loc.ψ M.L.a))) :
    ∃ D : GL n T.A, ShiftGE (V.pull f).grade (V.pull f).grade 0 D.val ∧
      ∀ x, (((V.pull f).basisChange D).P x).val = M.period (f.lift x) := by
  let φ := f.ψ.comp b.star.loc.ψ
  have hu : IsUnit (φ b.t) := b.star.inlet.unit.map f.ψ
  let v := (hu.pow M.L.m).unit
  let A := v⁻¹.val • M.L.D.map φ
  have hA : IsUnit A := by
    unfold A; rw [isUnit_iff_isUnit_det,det_smul,← RingHom.mapMatrix_apply,← RingHom.map_det,
      M.L.det,map_mul,map_pow]
    exact (v⁻¹.isUnit.pow _).mul ((hu.pow _).mul ha)
  refine ⟨hA.unit,?_,fun x => ?_⟩
  · intro i j e
    change v⁻¹.val * φ (M.L.D i j) = 0
    rw [M.L.shift e,map_zero,mul_zero]
  change (V.P (f.lift x)).val * A.map (T.eval x) = _
  have hv : T.eval x v⁻¹.val = (T.eval x (φ b.t) ^ M.L.m)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_pow,← map_mul]
    exact (congrArg (T.eval x) (Units.inv_mul v)).trans (map_one _)
  have eq : ((H b).eval (f.lift x)).comp b.star.loc.ψ = (T.eval x).comp φ := by
    rw [f.eval_lift]
    rfl
  rw [period,eq]
  unfold A
  rw [mat_map_smul,hv,Matrix.mul_smul]
  rfl

end JSP1045.Prym.Lattice.Chart.Model
#print axioms JSP1045.Prym.Lattice.Chart.Model.frame
