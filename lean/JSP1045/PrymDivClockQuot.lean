import JSP1045.PrymDivClockProduct
import JSP1045.PrymDivCoupledRestrict

/-! The arithmetic boundary of a tensor product in ordinary column
coordinates. Its defining exact sequence uses the full tensor logarithm. -/
noncomputable section
namespace JSP1045.Prym.Boundary.Block
open Matrix Function OAI.NumberTheory.Transcendence.Groups
open scoped Kronecker
variable {K n : Type} [Field K] [Fintype n] [DecidableEq n]
    {N P T : Matrix (Fin 2) (Fin 2) K}
    {β γ : Matrix Unit (Fin 2) K} (Z : Block N β) (W : Block P γ)
    (A : Matrix n n K)

def residue : (n × Fin 2 → K) →ₗ[K] Boundary A.mulVecLin :=
  (project A.mulVecLin).comp (Z.frame n).symm.toLinearMap

lemma residue_apply (u : (n → K) × (n → K)) :
    Z.residue A (Z.flatten n u) = project A.mulVecLin u := by
  change project A.mulVecLin ((Z.frame n).symm (Z.frame n u)) = _
  rw [LinearEquiv.symm_apply_apply]

theorem residue_onto : Surjective (Z.residue A) :=
  (coupled A.mulVecLin).range.mkQ_surjective.comp (Z.frame n).symm.surjective

theorem residue_kernel :
    (Z.residue A).ker = (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) K) +
      (1 : Matrix n n K) ⊗ₖ N).mulVecLin.range := by
  ext x
  obtain ⟨v,rfl⟩ := Z.flatten_surjective x
  rw [LinearMap.mem_ker,residue_apply,project,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨u,e⟩
    exact ⟨Z.flatten n u,(Z.logarithm A u).trans (congrArg _ e)⟩
  · rintro ⟨u,e⟩
    obtain ⟨u,rfl⟩ := Z.flatten_surjective u
    exact ⟨u,(Z.frame n).injective ((Z.logarithm A u).symm.trans e)⟩

lemma tensor_inertia (v : (n → K) × (n → K)) :
    (((1 + A) ⊗ₖ (1 + N)) - 1) *ᵥ Z.flatten n v =
      Z.flatten n (coupled A.mulVecLin (v.1,v.2 + v.1)) := by
  rw [flatten_apply,flatten_apply,coupled_apply,Matrix.sub_mulVec,Matrix.one_mulVec]
  simp only [Matrix.mulVec_add,kronecker_mulVec_vecTensor,Matrix.add_mulVec,
    Matrix.one_mulVec,Z.nil,add_zero,Matrix.mulVecLin_apply,map_add,LinearMap.add_apply]
  abel

theorem coinvariants :
    (Z.residue A).ker = (((1 + A) ⊗ₖ (1 + N)) - 1).mulVecLin.range := by
  ext x
  obtain ⟨v,rfl⟩ := Z.flatten_surjective x
  rw [LinearMap.mem_ker,residue_apply,project,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨⟨u,w⟩,rfl⟩
    refine ⟨Z.flatten n (u,w-u),?_⟩
    rw [Matrix.mulVecLin_apply,Z.tensor_inertia,sub_add_cancel]
  · rintro ⟨u,e⟩
    obtain ⟨u,rfl⟩ := Z.flatten_surjective u
    exact ⟨_,(Z.frame n).injective ((Z.tensor_inertia A u).symm.trans e)⟩

theorem arithmetic (B F : Matrix n n K) (c : K)
    (scaleB : ∀ x, F.mulVecLin (A.mulVecLin x) = c • B.mulVecLin (F.mulVecLin x))
    (shift : γ * (c • T) = β) (scale : T * N = c • (P * T)) :
    ∃ a : K, ∀ u : n × Fin 2 → K,
      W.residue B ((c • (F ⊗ₖ T)) *ᵥ u) = action F.mulVecLin a c scaleB (Z.residue A u) := by
  obtain ⟨a,h⟩ := Z.transport W F c shift scale
  refine ⟨a,fun u => ?_⟩
  obtain ⟨v,rfl⟩ := Z.flatten_surjective u
  rw [h,residue_apply,residue_apply]
  rfl

end JSP1045.Prym.Boundary.Block
#print axioms JSP1045.Prym.Boundary.Block.residue_kernel
#print axioms JSP1045.Prym.Boundary.Block.coinvariants
#print axioms JSP1045.Prym.Boundary.Block.arithmetic
