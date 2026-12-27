import JSP1045.PrymQuotient

/-! Coordinates of a length-two monodromy block relative to the given
coinvariant row. The chosen top lift need not be canonical. -/
noncomputable section
namespace JSP1045.Prym.Boundary
open Matrix
variable {K : Type} [Field K]
local notation "I₂" => Fin 2
local notation "Vec" => I₂ → K
local notation "Sq" => Matrix I₂ I₂ K
local notation "Lin" => Matrix Unit I₂ K

private lemma multiples {ι : Type} (A : Matrix ι I₂ K) (nonzero : A ≠ 0)
    {u v : Vec} (hu : A *ᵥ u = 0) (hv : A *ᵥ v = 0) (nz : v ≠ 0) :
    ∃ a : K, u = a • v := by
  obtain ⟨i,j,h⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra! n
    exact nonzero (Matrix.ext n)
  have x := congrFun hu i
  have y := congrFun hv i
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,Pi.zero_apply] at x y
  have minor : u 0 * v 1 = v 0 * u 1 := by
    revert h
    revert j
    rw [Fin.forall_fin_two]
    constructor <;> intro h <;> apply mul_right_cancel₀ h
    · linear_combination v 1 * x - u 1 * y
    · linear_combination u 0 * y - v 0 * x
  obtain ⟨k,hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra! n
    exact nz (funext n)
  refine ⟨u k / v k,?_⟩
  funext l
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hk]
  clear hk
  revert k l
  simp only [Fin.forall_fin_two]
  exact ⟨⟨trivial,(minor.trans (mul_comm _ _)).symm⟩,minor.trans (mul_comm _ _),trivial⟩

structure Block (N : Sq) (β : Lin) where
  v : Vec
  top : β *ᵥ v = 1
  bottom : β *ᵥ N *ᵥ v = 0
  nonzero : N *ᵥ v ≠ 0
  nil : N *ᵥ N *ᵥ v = 0



theorem block_exists {N : Matrix (Fin 2) (Fin 2) K} {β : Matrix Unit (Fin 2) K} (nz : N ≠ 0) (nil : N * N = 0) (kill : β * N = 0)
    (sur : Function.Surjective β.mulVec) : Nonempty (Block N β) := by
  obtain ⟨v,hv⟩ := sur 1
  obtain ⟨i,j,h⟩ : ∃ i j, N i j ≠ 0 := by
    by_contra! z
    exact nz (Matrix.ext z)
  have u : N *ᵥ N.col j = 0 := by
    funext k
    exact Matrix.ext_iff.mpr nil k j
  have b : β *ᵥ N.col j = 0 := by
    funext k
    exact Matrix.ext_iff.mpr kill k j
  refine ⟨v,hv,by rw [mulVec_mulVec,kill,zero_mulVec],?_,by rw [mulVec_mulVec,nil,zero_mulVec]⟩
  intro e
  obtain ⟨c,rfl⟩ := multiples N nz e u (fun eq => h (congrFun eq i))
  rw [Matrix.mulVec_smul,b,smul_zero] at hv
  exact zero_ne_one hv

lemma Block.expansion {N : Matrix (Fin 2) (Fin 2) K} {β : Matrix Unit (Fin 2) K} (Z : Block N β) (x : Vec) :
    ∃ a : K, x = (β *ᵥ x) () • Z.v + a • (N *ᵥ Z.v) := by
  have b : β ≠ 0 := fun h => by
    have t := Z.top
    rw (occs := .pos [1]) [h] at t
    rw [zero_mulVec] at t
    exact zero_ne_one t
  have h : β *ᵥ (x - (β *ᵥ x) () • Z.v) = 0 := by
    rw [Matrix.mulVec_sub,Matrix.mulVec_smul,Z.top]
    funext i
    cases i
    simp
  obtain ⟨a,t⟩ := multiples β b h Z.bottom Z.nonzero
  exact ⟨a,(sub_eq_iff_eq_add'.mp t)⟩

theorem block_transform {N P T : Matrix (Fin 2) (Fin 2) K} {β γ : Matrix Unit (Fin 2) K} (Z : Block N β) (W : Block P γ) (c : K)
    (shift : γ * (c • T) = β) (scale : T * N = c • (P * T)) :
    ∃ a : K, (c • T) *ᵥ Z.v = W.v + a • (P *ᵥ W.v) ∧
      (c • T) *ᵥ N *ᵥ Z.v = c • (P *ᵥ W.v) := by
  obtain ⟨a,h⟩ := W.expansion ((c • T) *ᵥ Z.v)
  rw [mulVec_mulVec,shift,Z.top,Pi.one_apply,one_smul] at h
  refine ⟨a,h,?_⟩
  have e : (c • T) * N = c • (P * (c • T)) := by
    rw [Matrix.smul_mul,scale,Matrix.mul_smul]
  rw [mulVec_mulVec,e,Matrix.smul_mulVec,← mulVec_mulVec,h,Matrix.mulVec_add,
    Matrix.mulVec_smul,W.nil,smul_zero,add_zero]

end JSP1045.Prym.Boundary
#print axioms JSP1045.Prym.Boundary.block_exists
#print axioms JSP1045.Prym.Boundary.block_transform
