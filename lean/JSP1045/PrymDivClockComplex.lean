import JSP1045.PrymDivClockObserved
import JSP1045.PrymArcInertia

/-! The length-two clock block for positive turn in complex
coordinates, normalized by the same rational row as the arithmetic lift. -/
noncomputable section
set_option maxHeartbeats 300000
namespace JSP1045.Prym.Cusp
open Matrix Function OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart LegendreFamily FlagGeneration.CurveDetection
open scoped Kronecker Matrix.Norms.Elementwise
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]

lemma column_complex {n m : Type} [Fintype n] [DecidableEq n] (u : Ix → ℚ)
    (Q : Matrix m (n × Ix) ℚ) (x : n → ℂ) :
    (Q * column n u).map η *ᵥ x = Q.map η *ᵥ vecTensor x (η ∘ u) := by
  rw [Matrix.map_mul,← mulVec_mulVec]
  congr 1
  funext i
  simp [column,Matrix.mulVec,dotProduct,apply_ite,vecTensor_apply,mul_comm]

lemma tensor_forward {n m : Type} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {K : Type} [Field K] [CharZero K]
    (A : Matrix n n ℚ) (B : Matrix m m ℚ) :
    ((1+A) ⊗ₖ (1+B)).map (algebraMap ℚ K) =
      ((1 + A.map (algebraMap ℚ K)) ⊗ₖ (1 + B.map (algebraMap ℚ K))) := by
  ext i j
  simp [Matrix.one_apply,apply_ite]

variable [Current] {S D : Hall} {b : CurveInduction S} {o : Hom D b.Y.H}
    {z : o.ψ b.t = 0} {V : Coeff (H b) Ix} (Z : ClockRows b o z V)
    {s : D.Mark} (a : Bank.Arc b o z (D.loc s))

theorem ClockRows.complex_block :
    ∃ B : Matrix Ix Ix ℚ, (V.tr _ _ a.inertia).val = 1 + B.map ρ ∧
      Nonempty (Boundary.Block (B.map η) (((Z.img s).row a).map η)) := by
  let R := Z.img s
  let U := R.faces.mark a.approach
  let T := ((R.faces.mark a.once.approach)⁻¹ * U).val
  have t : (V.tr _ _ a.inertia).val = T.map ρ :=
    congrArg Units.val (a.formula a.once V Z.good.P_eq R.faces R.nil)
  have e : U.val.map η * T.map η = NormedSpace.exp (-R.N) * U.val.map η :=
    a.inertia_exp V Z.good.P_eq R.faces R.nil T t
  have h : (-R.N)^2 = 0 := by rw [neg_sq]; exact Z.nil s
  have exp : NormedSpace.exp (-R.N) = 1 + -R.N := by
    rw [Grid.exp_of_pow_zero ℂ h]
    simp [Finset.sum_range_succ]
  have f : U.val.map η * (T-1).map η = -R.N * U.val.map η := by
    have tm : (T-1).map η = T.map η - 1 := by
      rw [← RingHom.mapMatrix_apply,map_sub,map_one]; rfl
    rw [tm,Matrix.mul_sub,Matrix.mul_one,e,exp,Matrix.add_mul,Matrix.one_mul,add_sub_cancel_left]
  refine ⟨T-1,?_,Boundary.block_exists ?_ ?_ ?_
    ((Matrix.surjective_mulVec_map_iff _ η).mpr (R.onto a (Z.sur s)))⟩
  · have tm : (T-1).map ρ = T.map ρ - 1 := by
      rw [← RingHom.mapMatrix_apply,map_sub,map_one]; rfl
    rw [tm,t]; abel
  · intro zero
    have h0 := congrArg (fun M => M * (GeneralLinearGroup.map η U)⁻¹.val) f
    rw [zero,Matrix.mul_zero,Matrix.zero_mul,Matrix.mul_assoc] at h0
    change 0 = -R.N * ((GeneralLinearGroup.map η U).val * _) at h0
    rw [Units.mul_inv,Matrix.mul_one] at h0
    exact Z.nonzero s (neg_eq_zero.mp h0.symm)
  · apply mat_cancel_left (mulVec_injective_iff_isUnit.mpr (GeneralLinearGroup.map η U).isUnit)
    change U.val.map η * _ = U.val.map η * _
    rw [← Matrix.mul_assoc,f,Matrix.mul_assoc,f,← Matrix.mul_assoc,← pow_two,h,
      Matrix.zero_mul,Matrix.mul_zero]
  · change (R.β * U.val).map η * _ = _
    rw [Matrix.map_mul,Matrix.mul_assoc,f,← Matrix.mul_assoc,Matrix.mul_neg,R.kill,
      neg_zero,Matrix.zero_mul]

end JSP1045.Prym.Cusp
#print axioms JSP1045.Prym.Cusp.ClockRows.complex_block
