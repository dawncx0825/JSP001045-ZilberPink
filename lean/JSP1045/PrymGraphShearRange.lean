import JSP1045.PrymDivGraphReduction
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! A clock shear changes only the choice of basis of the rational
subquotient graph. This is valid for rectangular de Rham generators. -/
noncomputable section
set_option maxHeartbeats 340000
namespace JSP1045.Prym.Graph
open Matrix Function OAI.NumberTheory.Transcendence Groups
local notation "η" => algebraMap ℚ ℂ
variable {n m l k r : Type} [Fintype n] [Fintype m] [Fintype l] [Fintype k] [Fintype r]
    [DecidableEq k] [DecidableEq l]
    {i : Matrix n k ℚ} {j : Matrix l k ℚ} {P : Matrix n n ℚ}

lemma shear_operator (inj : Injective i.mulVec) (sq : P * P = 0)
    (sh : ∀ x, ∃ y, i *ᵥ y = P *ᵥ (i *ᵥ x) ∧ j *ᵥ y = 0) :
    ∃ D : Matrix k k ℂ, i.map η * D = P.map η * i.map η ∧ j.map η * D = 0 ∧ D * D = 0 := by
  have b : (P*i).mulVecLin.range ≤ i.mulVecLin.range := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,e,_⟩ := sh x
    exact ⟨y,e.trans (mulVec_mulVec ..)⟩
  obtain ⟨D,d⟩ := mat_range_lift b
  have z : j * D = 0 := by
    apply mulVec_injective
    funext x
    obtain ⟨y,e,t⟩ := sh x
    have w : D *ᵥ x = y := inj (by rw [mulVec_mulVec,d,← mulVec_mulVec,e])
    rw [← mulVec_mulVec,w,t,zero_mulVec]
  have dd : D * D = 0 := by
    apply mat_cancel_left inj
    rw [← Matrix.mul_assoc,d,Matrix.mul_assoc,d,← Matrix.mul_assoc,sq,Matrix.zero_mul,Matrix.mul_zero]
  refine ⟨D.map η,?_,?_,?_⟩
  · rw [← Matrix.map_mul,d,Matrix.map_mul]
  · rw [← Matrix.map_mul,z,Matrix.map_zero _ (map_zero _)]
  rw [← Matrix.map_mul,dd,Matrix.map_zero _ (map_zero _)]

lemma shear_range (A : Matrix m k ℂ) (D : Matrix k k ℂ) (dd : D * D = 0) (c : ℂ) :
    (A * (1 - c • D)).mulVecLin.range = A.mulVecLin.range := by
  have e : A * (1 - c • D) * (1 + c • D) = A := by
    rw [Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,
      Matrix.smul_mul,Matrix.mul_smul,dd,smul_zero,smul_zero,add_zero,add_sub_cancel_right,
      Matrix.mul_one]
  apply le_antisymm
  · rw [mulVecLin_mul];exact LinearMap.range_comp_le_range _ _
  conv_lhs => rw [← e,mulVecLin_mul]
  exact LinearMap.range_comp_le_range _ _

theorem clock_range (inj : Injective i.mulVec) (sq : P * P = 0)
    (sh : ∀ x, ∃ y, i *ᵥ y = P *ᵥ (i *ᵥ x) ∧ j *ᵥ y = 0)
    (L : Matrix m n ℚ) (c : ℂ) (X : Matrix n r ℂ) (Y : Matrix l r ℂ)
    (e : (fromRows X Y).mulVecLin.range = ((fromRows i j).map η).mulVecLin.range) :
    (fromRows (L.map η * (X - c • (P.map η * X))) Y).mulVecLin.range =
      ((fromRows (L*i) j).map η).mulVecLin.range := by
  obtain ⟨D,d,z,dd⟩ := shear_operator inj sq sh
  let B := fromBlocks (L.map η - c • (L.map η * P.map η)) (0 : Matrix m l ℂ)
    (0 : Matrix l n ℂ) (1 : Matrix l l ℂ)
  have h : (B * fromRows X Y).mulVecLin.range = (B * (fromRows i j).map η).mulVecLin.range := by
    rw [mulVecLin_mul,mulVecLin_mul,LinearMap.range_comp,LinearMap.range_comp,e]
  rw [← shear_range ((fromRows (L*i) j).map η) D dd c]
  convert h using 2
  · simp [B,fromBlocks_mul_fromRows,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_sub,
      Matrix.mul_smul,Matrix.mul_assoc]
  · rw [fromRows_map,fromRows_mul]
    simp [B,fromBlocks_mul_fromRows,fromRows_map,Matrix.map_mul,
      Matrix.mul_sub,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc,d,z]

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.clock_range
