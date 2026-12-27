import JSP1045.PrymDivClockQuot

/-! A normalized lift of the top of a length-two block identifies the
coinvariants with the first tensor factor. A different lift changes this
coordinate by the rank-one-block shear. -/
noncomputable section
namespace JSP1045.Prym.Boundary.Block
open Matrix Function OAI.NumberTheory.Transcendence.Groups
open scoped Kronecker
variable {K n Y : Type} [Field K] [Fintype n] [DecidableEq n]
    [AddCommGroup Y] [Module K Y]
    {N : Matrix (Fin 2) (Fin 2) K}
    {β : Matrix Unit (Fin 2) K} (Z : Block N β)
    {u : Fin 2 → K} (hu : β *ᵥ u = 1)

include hu in
lemma lower : N *ᵥ u = N *ᵥ Z.v := by
  obtain ⟨a,h⟩ := Z.expansion u
  rw [hu,Pi.one_apply,one_smul] at h
  rw [h,mulVec_add,mulVec_smul,Z.nil,smul_zero,add_zero]

def recenter (hu : β *ᵥ u = 1) : Block N β where
  v := u
  top := hu
  bottom := by rw [Z.lower hu,Z.bottom]
  nonzero := by rw [Z.lower hu]; exact Z.nonzero
  nil := by rw [Z.lower hu,Z.nil]

variable (A : Matrix n n K) (Q : (n × Fin 2 → K) →ₗ[K] Y)
    (ker : Q.ker = (((1 + A) ⊗ₖ (1 + N)) - 1).mulVecLin.range)

include Z hu ker in
theorem read (sq : A * A = 0) (x y : n → K) :
    Q (vecTensor x u + vecTensor y (N *ᵥ u)) = Q (vecTensor (x - A *ᵥ y) u) := by
  let W := Z.recenter hu
  have ht : ∀ x, A.mulVecLin (A.mulVecLin x) = 0 := by
    intro i
    rw [mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,sq,zero_mulVec]
  have h : W.residue A (W.flatten n (x,y)) = W.residue A (W.flatten n (x - A *ᵥ y,0)) := by
    rw [residue_apply,residue_apply,project_eq_iff ht]
    simp
  rw [← sub_eq_zero,← map_sub,← LinearMap.mem_ker,ker,← W.coinvariants,
    LinearMap.mem_ker,map_sub,sub_eq_zero]
  simp only [flatten_apply,map_zero,LinearMap.zero_apply,add_zero] at h
  exact h

include Z hu ker in
theorem bijective (sq : A * A = 0) (epi : Surjective Q) :
    Bijective (fun x => Q (vecTensor x u)) := by
  let W := Z.recenter hu
  constructor
  · intro x y h
    change Q (vecTensor x u) = Q (vecTensor y u) at h
    rw [← sub_eq_zero,← map_sub,← LinearMap.mem_ker,ker,← W.coinvariants,
      LinearMap.mem_ker,map_sub,sub_eq_zero] at h
    have e : W.residue A (W.flatten n (x,0)) = W.residue A (W.flatten n (y,0)) := by
      simp only [flatten_apply,map_zero,LinearMap.zero_apply,add_zero]
      exact h
    have ht : ∀ x, A.mulVecLin (A.mulVecLin x) = 0 := by
      intro i
      rw [mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,sq,zero_mulVec]
    rw [residue_apply,residue_apply,project_eq_iff ht] at e
    simpa using e
  intro z
  obtain ⟨t,rfl⟩ := epi z
  obtain ⟨⟨x,y⟩,rfl⟩ := W.flatten_surjective t
  exact ⟨_,(Z.read hu A Q ker sq x y).symm⟩

end JSP1045.Prym.Boundary.Block
#print axioms JSP1045.Prym.Boundary.Block.read
#print axioms JSP1045.Prym.Boundary.Block.bijective
