import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Complex.Basic

/-! Rational tests for a complex column. There can be arbitrarily
many rows. Rational projections on the scalar field commute with
each rational row, and an inverse on the first coordinate reassembles
the solution over the complex numbers. -/
noncomputable section
namespace JSP1045.Prym.Graph
open Matrix Function
variable {n k l : Type} [Fintype n] [Fintype k] [Fintype l]
local notation "η" => algebraMap ℚ ℂ

lemma rational_row (φ : ℂ →ₗ[ℚ] ℚ) (u : n → ℚ) (x : n → ℂ) :
    φ ((η ∘ u) ⬝ᵥ x) = u ⬝ᵥ (φ ∘ x) := by
  rw [dotProduct,dotProduct,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change φ (η (u j) * x j) = u j * φ (x j)
  rw [← Algebra.smul_def,map_smul,smul_eq_mul]

lemma rational_matrix (φ : ℂ →ₗ[ℚ] ℚ) (A : Matrix n k ℚ) (x : k → ℂ) :
    φ ∘ (A.map η *ᵥ x) = A *ᵥ (φ ∘ x) :=
  funext fun j => rational_row φ (A j) x

lemma rational_ext {x y : n → ℂ}
    (h : ∀ φ : ℂ →ₗ[ℚ] ℚ, φ ∘ x = φ ∘ y) : x = y := by
  funext j
  apply sub_eq_zero.mp
  refine (Module.forall_dual_apply_eq_zero_iff ℚ _).mp fun φ => ?_
  rw [map_sub,sub_eq_zero]
  exact congrFun (h φ) j

theorem projected_columns (i : Matrix n k ℚ) (j : Matrix l k ℚ)
    (hi : Injective i.mulVec) (x : n → ℂ) (y : l → ℂ)
    (tests : ∀ φ : ℂ →ₗ[ℚ] ℚ, ∃ t, i *ᵥ t = φ ∘ x ∧ j *ᵥ t = φ ∘ y) :
    ∃ t, i.map η *ᵥ t = x ∧ j.map η *ᵥ t = y := by
  classical
  obtain ⟨r,e⟩ := i.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let v := (LinearMap.toMatrix' r).map η *ᵥ x
  have test (φ : ℂ →ₗ[ℚ] ℚ) : i *ᵥ (φ ∘ v) = φ ∘ x ∧ j *ᵥ (φ ∘ v) = φ ∘ y := by
    obtain ⟨t,a,b⟩ := tests φ
    have h : φ ∘ v = t := by
      unfold v
      rw [rational_matrix,← a,LinearMap.toMatrix'_mulVec]
      exact LinearMap.congr_fun e t
    rw [h]
    exact ⟨a,b⟩
  exact ⟨v,rational_ext (fun φ => (rational_matrix φ i v).trans (test φ).1),
    rational_ext (fun φ => (rational_matrix φ j v).trans (test φ).2)⟩

theorem complex_tests (i : Matrix n k ℚ) (j : Matrix l k ℚ)
    (hi : Injective i.mulVec) (x : n → ℂ) (y : l → ℂ) {ι κ : Type*}
    (u : ι → n → ℚ) (v : κ → n → ℚ) (w : κ → l → ℚ)
    (tests : ∀ a b, (∀ z, u z ⬝ᵥ a = 0) →
      (∀ z, v z ⬝ᵥ a = w z ⬝ᵥ b) → ∃ t, i *ᵥ t = a ∧ j *ᵥ t = b)
    (zero : ∀ z, (η ∘ u z) ⬝ᵥ x = 0)
    (edge : ∀ z, (η ∘ v z) ⬝ᵥ x = (η ∘ w z) ⬝ᵥ y) :
    ∃ t, i.map η *ᵥ t = x ∧ j.map η *ᵥ t = y := by
  apply projected_columns i j hi x y
  intro φ
  apply tests
  · intro z
    rw [← rational_row,zero,map_zero]
  · intro z
    rw [← rational_row,edge,rational_row]

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.complex_tests

