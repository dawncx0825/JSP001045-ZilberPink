import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement

noncomputable section
namespace JSP1045.Jacobi
open Matrix
open scoped MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℝ}

lemma det_unit_add (h : A.PosSemidef) : 1 ≤ (1+A).det := by
  let f := Unitary.conjStarAlgAut ℝ _ h.1.eigenvectorUnitary
  have t : 1 + A = f (diagonal (fun i => 1 + h.1.eigenvalues i)) := by
    have e : diagonal (fun i => 1 + h.1.eigenvalues i) =
        (1 : Matrix ι ι ℝ) + diagonal h.1.eigenvalues := by
      ext i j; by_cases w : i = j <;> simp [w]
    rw [e,map_add,map_one]; exact congrArg (1 + ·) h.1.spectral_theorem
  rw [t]
  simpa [f,-Unitary.conjStarAlgAut_apply] using
    (Finset.one_le_prod₀ (s := Finset.univ)
      (f := fun i => 1 + h.1.eigenvalues i) (fun i _ => le_add_of_nonneg_right (h.eigenvalues_nonneg i)))

theorem det_mono_pos (ha : A.PosDef) (h : (B-A).PosSemidef) : A.det ≤ B.det := by
  obtain ⟨C,e⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  change B - A = Cᴴ * C at e
  have f : B = A * (1 + A⁻¹ * Cᴴ * C) := by
    rw [Matrix.mul_add,Matrix.mul_one,← Matrix.mul_assoc,← Matrix.mul_assoc,
      mul_nonsing_inv _ ha.det_pos.ne'.isUnit,Matrix.one_mul,← e,add_sub_cancel]
  rw [f,det_mul,det_one_add_mul_comm,← Matrix.mul_assoc]
  exact le_mul_of_one_le_right ha.det_pos.le
    (det_unit_add (ha.posSemidef.inv.mul_mul_conjTranspose_same _))

end JSP1045.Jacobi
#print axioms JSP1045.Jacobi.det_mono_pos
