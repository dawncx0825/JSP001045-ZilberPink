import JSP1045.PrymDivClockBasis
import JSP1045.PrymDivCoupledPath
import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix

/-! The two-column model describes the actual Kronecker tensor.
The comparison intertwines both the coupled logarithm and the
twisted arithmetic transport. -/
noncomputable section
namespace JSP1045.Prym.Boundary.Block
open Matrix Function Module OAI.NumberTheory.Transcendence.Groups
open scoped Kronecker

variable {K n m : Type} [Field K]
    {N P T : Matrix (Fin 2) (Fin 2) K}
    {β γ : Matrix Unit (Fin 2) K} (Z : Block N β) (W : Block P γ)

def flatten (n : Type) : (n → K) × (n → K) →ₗ[K] (n × Fin 2 → K) :=
  (vecTensor.flip Z.v).coprod (vecTensor.flip (N *ᵥ Z.v))

lemma flatten_apply (u : (n → K) × (n → K)) :
    Z.flatten n u = vecTensor u.1 Z.v + vecTensor u.2 (N *ᵥ Z.v) := rfl

theorem flatten_surjective [Finite n] : Surjective (Z.flatten n) := by
  intro u
  induction u using vecTensor_induction with
  | tmul x y =>
    obtain ⟨a,h⟩ := Z.expansion y
    refine ⟨((β *ᵥ y) () • x,a • x),?_⟩
    rw [flatten_apply]
    dsimp only
    rw [vecTensor_smul_left,vecTensor_smul_left]
    have e := congrArg (vecTensor x) h
    rw [map_add,map_smul,map_smul] at e
    exact e.symm
  | add x y hx hy =>
    obtain ⟨z,rfl⟩ := hx
    obtain ⟨t,rfl⟩ := hy
    exact ⟨z+t,map_add _ _ _⟩

variable [Fintype n]

def frame (n : Type) [Fintype n] : ((n → K) × (n → K)) ≃ₗ[K] (n × Fin 2 → K) :=
  LinearEquiv.ofBijective (Z.flatten n)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Module.finrank_prod,Nat.mul_two])).mpr Z.flatten_surjective,
      Z.flatten_surjective⟩

theorem logarithm [DecidableEq n] (A : Matrix n n K) (u : (n → K) × (n → K)) :
    (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) K) + (1 : Matrix n n K) ⊗ₖ N) *ᵥ
      Z.flatten n u = Z.flatten n (coupled A.mulVecLin u) := by
  rw [flatten_apply,flatten_apply,coupled_apply]
  simp only [Matrix.add_mulVec,Matrix.mulVec_add,kronecker_mulVec_vecTensor,Matrix.one_mulVec,
    Z.nil,map_zero,add_zero,Matrix.mulVecLin_apply,vecTensor_add_left]
  abel

theorem transport (A : Matrix m n K) (c : K)
    (shift : γ * (c • T) = β) (scale : T * N = c • (P * T)) :
    ∃ a : K, ∀ u : (n → K) × (n → K),
      (c • (A ⊗ₖ T)) *ᵥ Z.flatten n u = W.flatten m (liftPair A.mulVecLin a c u) := by
  obtain ⟨a,v,w⟩ := block_transform Z W c shift scale
  refine ⟨a,fun u => ?_⟩
  rw [← Matrix.kronecker_smul,flatten_apply,Matrix.mulVec_add,kronecker_mulVec_vecTensor,
    kronecker_mulVec_vecTensor,v,w,flatten_apply,liftPair_apply]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,Matrix.mulVecLin_apply]
  abel

end JSP1045.Prym.Boundary.Block
#print axioms JSP1045.Prym.Boundary.Block.frame
#print axioms JSP1045.Prym.Boundary.Block.logarithm
#print axioms JSP1045.Prym.Boundary.Block.transport
