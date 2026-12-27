import JSP1045.PrymDivClockF
import JSP1045.PrymFocusPanel

/-! The endomorphism of the coupled rows coming from the clock is
algebraic in de Rham coordinates. The scalar is the period of Q(1). -/
noncomputable section
set_option maxHeartbeats 380000
namespace JSP1045.Prym.TwoStep
open Matrix Function OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups IteratedPeriods
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart LegendreFamily FlagGeneration.CurveDetection Cusp
open scoped Kronecker
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]

variable [Current] {S D : Hall} {b : CurveInduction S} {o : Hom D b.Y.H}
    {z : o.ψ b.t = 0} {s : D.Mark} (a : Bank.Arc b o z (D.loc s))
    {W : Coeff (H b) Ix} {M : Matrix Ix Ix ℂ} {E : GL Ix ℂ}
    (h : FaceLimit b (o.pt (D.loc s)) W.P M E)
    {B : Matrix Ix Ix ℚ}

theorem clock_mark (good : W.Good) (sq : M^2 = 0)
    (rel : M * E.val = E.val * Cusp.N) (f : (W.tr _ _ a.inertia).val = 1 + B.map ρ) :
    (h.marked a.approach).val * residue 0 =
      tatePeriod⁻¹ • ((-B).map η * (h.marked a.approach).val) := by
  have q : (W.tr _ _ a.inertia).val = (1+B).map ρ := by
    rw [f,map_plus,Matrix.map_one _ (map_zero _) (map_one _)]
  let U := GeneralLinearGroup.map η (h.mark a.approach)
  have tr := a.inertia_exp W good.P_eq h ⟨2,sq⟩ _ q
  have ex : NormedSpace.exp (-M) = 1 + -M := by
    rw [Grid.exp_of_pow_zero ℂ (show (-M)^2 = 0 by rw [neg_sq,sq])]
    simp [Finset.sum_range_succ]
  have e : U.val * (-B).map η = M * U.val := by
    rw [ex,map_plus,Matrix.map_one _ (map_zero _) (map_one _)] at tr
    change U.val * (1 + B.map η) = (1 + -M) * U.val at tr
    rw [Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,Matrix.one_mul,add_right_inj] at tr
    rw [map_minus,Matrix.mul_neg,tr,Matrix.neg_mul,neg_neg]
  change (U⁻¹ * E).val * _ = _ • (_ * (U⁻¹ * E).val)
  apply mat_cancel_left (minj_gl U)
  have p : U.val * (U⁻¹ * E).val = E.val := by rw [← Units.val_mul,mul_inv_cancel_left]
  rw [Matrix.mul_smul,← Matrix.mul_assoc,← Matrix.mul_assoc,p,e,Matrix.mul_assoc,p,rel,
    Cusp.N,Matrix.mul_smul]
  exact (inv_smul_smul₀ tatePeriod_ne_zero _).symm

variable {n m : Type} [DecidableEq n] [Fintype n] [Fintype m] [DecidableEq m]
    {V : Coeff (H b) n} (R : Model b V)
    {P : Matrix m (n × Ix) ℂ} (Y : Bank.ImageAt b (o.pt (D.loc s)) (R.pair W) P)

include h in
theorem row_mark (gv : V.Good) (gw : W.Good)
    (sq : M^2 = 0) (rel : M * E.val = E.val * Cusp.N)
    (f : (W.tr _ _ a.inertia).val = 1 + B.map ρ)
    {N : Matrix n n ℂ} {C : GL n ℂ} (nil : IsNilpotent N)
    (lim : FaceLimit b (o.pt (D.loc s)) R.localCoeff.P N C)
    (L : Matrix m m ℚ)
    (act : L * Y.row a = Y.row a * ((1 : Matrix n n ℚ) ⊗ₖ (-B))) :
    P * ((1 : Matrix n n ℂ) ⊗ₖ residue 0) = tatePeriod⁻¹ • (L.map η * P) := by
  have e : ∀ x, ((R.pair W).P x).val =
      tatePeriod⁻¹ • ((R.localCoeff.P x).val ⊗ₖ (W.P x).val) := by
    intro x
    rw [Model.pair,Coeff.plus_P_val,Coeff.tensor_P,glTens_val]
  have nm : IsNilpotent M := ⟨2,sq⟩
  have p := Y.evaluate_mark (R.pair_equiv W gv gw) a (lim.tensor h _ e)
    (isNilpotent_kroneckerSum nil nm)
  rw [lim.marked_tensor h nil nm _ e] at p
  have eq := congrArg (fun U : Matrix m (n × Ix) ℚ => U.map η) act
  rw [Matrix.map_mul,Matrix.map_mul,map_kron,Matrix.map_one _ (map_zero _) (map_one _)] at eq
  rw [p,← Matrix.mul_assoc (L.map η),eq,Matrix.mul_assoc,Matrix.mul_assoc]
  simp only [Matrix.smul_mul,Matrix.mul_smul,← mul_kronecker_mul,Matrix.mul_one,
    Matrix.one_mul,clock_mark a h gw sq rel f,kronecker_smul]

end JSP1045.Prym.TwoStep
#print axioms JSP1045.Prym.TwoStep.row_mark
