import JSP1045.PrymSpanReindex

/-! Conjugating the logarithm of the inverse inertia in different
Betti coordinates, allowing different finite indexing types. -/
noncomputable section
namespace JSP1045.Prym.Near.spanGraph
open Function Matrix
variable {K : Type} [Field K] {m n : Type} [DecidableEq m] [DecidableEq n] [Fintype m] [Fintype n]
    {D : Matrix m n K} {A : GL m K} {B : GL n K}

theorem inverse_mul (h : D * B.val = A.val * D) :
    D * B⁻¹.val = A⁻¹.val * D := by
  calc
    _ = A⁻¹.val * (A.val * D) * B⁻¹.val := by
      rw [← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul]
    _ = _ := by rw [← h,Matrix.mul_assoc,Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one]

theorem shear (h : D * B.val = A.val * D) (x : n → K) (z : K) :
    D *ᵥ (x + z • ((B⁻¹.val - 1) *ᵥ x)) =
      D *ᵥ x + z • ((A⁻¹.val - 1) *ᵥ (D *ᵥ x)) := by
  rw [Matrix.mulVec_add,Matrix.mulVec_smul,mulVec_mulVec,Matrix.mul_sub,Matrix.mul_one,
    inverse_mul h,mulVec_mulVec,Matrix.sub_mul,Matrix.one_mul]

end JSP1045.Prym.Near.spanGraph
#print axioms JSP1045.Prym.Near.spanGraph.shear
