import JSP1045.PrymDivClockLift

/-! The weights of the quotient, in the coordinates of a normalized clock
lift. Only the square-zero hypothesis on the first tensor factor is used. -/
noncomputable section
set_option maxHeartbeats 360000
namespace JSP1045.Prym.Boundary.Block
open Matrix Function OAI.NumberTheory.Transcendence.Groups
open scoped Kronecker
variable {K n Y : Type} [Field K] [CharZero K] [Fintype n] [DecidableEq n]
    [AddCommGroup Y] [Module K Y]
    {N : Matrix (Fin 2) (Fin 2) K}
    {β : Matrix Unit (Fin 2) K} (Z : Block N β)
    (A : Matrix n n K) (Q : (n × Fin 2 → K) →ₗ[K] Y)
    (L : (n → K) →ₗ[K] Y)


omit [CharZero K] in
private lemma kernel_one (x y : n → K) :
    ((1 + A) ⊗ₖ (1 + N) - 1) *ᵥ Z.flatten n (x,y) = 0 ↔ A *ᵥ x = 0 ∧ x + A *ᵥ y = 0 := by
  have inj : Injective (Z.flatten n) := (Z.frame n).injective
  rw [Z.tensor_inertia,← map_zero (Z.flatten n),inj.eq_iff,coupled_apply,Prod.mk.injEq]
  simp only [Prod.fst_zero, Prod.snd_zero,Matrix.mulVecLin_apply,mulVec_add]
  exact and_congr_right fun h => by rw [h,add_zero]

private lemma kernel_two (sq : A * A = 0) (x y : n → K) :
    ((1 + A) ⊗ₖ (1 + N) - 1)^2 *ᵥ Z.flatten n (x,y) = 0 ↔ A *ᵥ x = 0 := by
  rw [pow_two,← mulVec_mulVec,Z.tensor_inertia,coupled_apply,Z.kernel_one]
  simp only [mulVecLin_apply,mulVec_add,mulVec_mulVec,sq,zero_mulVec,add_zero,true_and]
  rw [← two_smul K,smul_eq_zero,or_iff_right (two_ne_zero' K)]

variable (ker : Q.ker = (((1 + A) ⊗ₖ (1 + N) - 1)).mulVecLin.range) (l : ∀ x, L x = Q (vecTensor x Z.v))
    (sq : A * A = 0)
include ker l sq

private lemma dec (x y : n → K) :
    Q (Z.flatten n (x,y)) = L (x - A *ᵥ y) := by
  rw [l]
  exact Z.read Z.top A Q ker sq x y

theorem weight_zero :
    (((1 + A) ⊗ₖ (1 + N) - 1)).mulVecLin.ker.map Q = A.mulVecLin.range.map L := by
  ext z
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨⟨x,y⟩,rfl⟩ := Z.flatten_surjective u
    obtain ⟨_,e⟩ := (Z.kernel_one A x y).mp hu
    rw [Z.dec A Q L ker l sq]
    refine ⟨_,⟨-y-y,?_⟩,rfl⟩
    rw [mulVecLin_apply,mulVec_sub,mulVec_neg,eq_neg_of_add_eq_zero_left e]
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    let y := (2:K)⁻¹ • x
    refine ⟨Z.flatten n (A *ᵥ y,-y),(Z.kernel_one A _ _).mpr ?_,?_⟩
    · rw [mulVec_mulVec,sq,zero_mulVec,mulVec_neg,add_neg_cancel]
      trivial
    change Q (Z.flatten n (A *ᵥ y,-y)) = L (A *ᵥ x)
    rw [Z.dec A Q L ker l sq,mulVec_neg,sub_neg_eq_add,← mulVec_add,← two_smul K,
      show (2:K) • y = x by exact smul_inv_smul₀ (two_ne_zero' K) _]

theorem weight_one :
    (((1 + A) ⊗ₖ (1 + N) - 1)^2).mulVecLin.ker.map Q = A.mulVecLin.ker.map L := by
  ext z
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨⟨x,y⟩,rfl⟩ := Z.flatten_surjective u
    have e := (Z.kernel_two A sq x y).mp hu
    rw [Z.dec A Q L ker l sq]
    refine ⟨_,?_,rfl⟩
    change A *ᵥ (x - A *ᵥ y) = 0
    rw [mulVec_sub,e,mulVec_mulVec,sq,zero_mulVec,sub_zero]
  · rintro ⟨x,hx,rfl⟩
    refine ⟨Z.flatten n (x,0),(Z.kernel_two A sq x 0).mpr hx,?_⟩
    rw [Z.dec A Q L ker l sq,mulVec_zero,sub_zero]

end JSP1045.Prym.Boundary.Block
#print axioms JSP1045.Prym.Boundary.Block.weight_zero
#print axioms JSP1045.Prym.Boundary.Block.weight_one
