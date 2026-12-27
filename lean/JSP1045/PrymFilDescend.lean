import JSP1045.PrymDivClockW

/-! Descend the forward Prym residue through the full tensor
coinvariant quotient. It is equally the inverse clock residue. -/
noncomputable section
namespace JSP1045.Prym.TwoStep
open Matrix Function OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open scoped Kronecker
local notation "η" => algebraMap ℚ ℂ
local notation "I₂" => Fin 2
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m]

theorem descend (A : Matrix n n ℚ) (B : Matrix I₂ I₂ ℚ)
    (Q : Matrix m (n × I₂) ℚ) (onto : Surjective Q.mulVec)
    (ker : (Q.map η).mulVecLin.ker = (((1 + A) ⊗ₖ (1 + B)).map η - 1).mulVecLin.range)
    (sq : B * B = 0) :
    ∃ N : Matrix m m ℚ, N * Q = Q * ((1 : Matrix n n ℚ) ⊗ₖ (-B)) ∧
      ∀ u : I₂ → ℚ, N * (Q * Cusp.column n u) = Q * Cusp.column n u * A := by
  let T := (1 + A) ⊗ₖ (1 + B)
  let X := A ⊗ₖ (1 : Matrix I₂ I₂ ℚ)
  let Y := (1 : Matrix n n ℚ) ⊗ₖ (-B)
  have k : Q.mulVecLin.ker = (T - 1).mulVecLin.range := by
    apply mat_exact_iff.mp
    apply (mat_exact_scalar η _ _).mp
    apply mat_exact_iff.mpr
    rw [← RingHom.mapMatrix_apply,map_sub,map_one]
    exact ker
  have zero := mat_exact_mul (mat_exact_iff.mpr k)
  have fixed : Q * T = Q := by rwa [Matrix.mul_sub,Matrix.mul_one,sub_eq_zero] at zero
  have commute : X * (T-1) = (T-1) * X := by
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul]
    unfold X T
    rw [← mul_kronecker_mul,← mul_kronecker_mul,Matrix.mul_add A,Matrix.add_mul _ A A,
      Matrix.mul_one,Matrix.one_mul,Matrix.mul_one,Matrix.one_mul]
  have desc : Q.mulVecLin.ker ≤ (Q * X).mulVecLin.ker := by
    rw [k,mat_range_le_ker,Matrix.mul_assoc,commute,← Matrix.mul_assoc,zero,Matrix.zero_mul]
  obtain ⟨N,e⟩ := mat_ker_desc onto desc
  have equal : Q * X = Q * Y := by
    have aux := congrArg (· * ((1 : Matrix n n ℚ) ⊗ₖ (1 + -B))) fixed
    have ib : (1+B) * (1 + -B) = 1 := by
      rw [Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,Matrix.mul_neg,sq]
      abel
    unfold T at aux
    rw [Matrix.mul_assoc,← mul_kronecker_mul,Matrix.mul_one,ib,add_kronecker,kronecker_add,
      Matrix.mul_add,Matrix.mul_add,add_right_inj] at aux
    exact aux
  refine ⟨N,e.trans equal,fun u => ?_⟩
  rw [← Matrix.mul_assoc,e,Matrix.mul_assoc,Matrix.mul_assoc]
  congr 1
  ext ⟨i,a⟩ j
  simp [X,Cusp.column,Matrix.mul_apply,Matrix.one_apply,Fintype.sum_prod_type,
    mul_ite,mul_comm]

end JSP1045.Prym.TwoStep
#print axioms JSP1045.Prym.TwoStep.descend
