import JSP1045.PinkGrowthTransfer
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! A fixed integral Gram matrix for the Cartan-twisted pairing gives
one denominator for all the moving positive metrics. -/
noncomputable section
namespace JSP1045.PinkGrowth
open Module Matrix
open scoped InnerProductSpace
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem gram_apply (b : Basis ι ℝ V) (σ : V ≃ₗᵢ[ℝ] V)
    (M : Matrix ι ι ℤ) (h : ∀ i j, ⟪σ (b j),b i⟫_ℝ = (M i j : ℝ))
    (v : ι → ℝ) (i : ι) :
    (M.map (Int.castRingHom ℝ) *ᵥ v) i = ⟪σ (b.equivFun.symm v),b i⟫_ℝ := by
  rw [b.equivFun_symm_apply,map_sum,sum_inner]
  simp only [mulVec,dotProduct,Matrix.map_apply,Int.coe_castRingHom,map_smul,
    real_inner_smul_left,h,mul_comm]

theorem gram_det (b : Basis ι ℝ V) (σ : V ≃ₗᵢ[ℝ] V)
    (M : Matrix ι ι ℤ) (h : ∀ i j, ⟪σ (b j),b i⟫_ℝ = (M i j : ℝ)) :
    0 < |(M.det : ℝ)| := by
  apply abs_pos.mpr
  by_contra z
  have dt : (M.map (Int.castRingHom ℝ)).det = 0 := ((Int.castRingHom ℝ).map_det M).symm.trans z
  obtain ⟨v,ne,e⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr dt
  let x := σ (b.equivFun.symm v)
  have ex (i : ι) : ⟪x,b i⟫_ℝ = 0 := by rw [← gram_apply b σ M h,e]; rfl
  have eq : ⟪x,x⟫_ℝ = 0 := by
    nth_rw 2 [← b.sum_repr x]
    rw [inner_sum]
    simp only [real_inner_smul_right,ex,mul_zero,Finset.sum_const_zero]
  have : σ (b.equivFun.symm v) = 0 := inner_self_eq_zero.mp eq
  exact ne (b.equivFun.symm.injective (σ.injective (by rw [this,map_zero,map_zero])))

theorem gram_dual (Γ : Submodule ℤ V) (b : Basis ι ℝ V) (hb : ∀ i, b i ∈ Γ)
    (σ : V ≃ₗᵢ[ℝ] V) (M : Matrix ι ι ℤ)
    (h : ∀ i j, ⟪σ (b j),b i⟫_ℝ = (M i j : ℝ))
    (y : V) (hy : ∀ z ∈ Γ, ∃ m : ℤ, ⟪y,z⟫_ℝ = m) :
    ∃ w ∈ Γ, ‖w‖ = |(M.det : ℝ)| * ‖y‖ := by
  choose z hz using fun i => hy (b i) (hb i)
  let v := b.equivFun (σ.symm y)
  let φ := Int.castRingHom ℝ
  have mv : M.map φ *ᵥ v = φ ∘ z := by
    funext i
    rw [gram_apply b σ M h]
    simpa [v,φ] using hz i
  let w := M.adjugate *ᵥ z
  have co : φ ∘ w = (M.det : ℝ) • v := by
    calc
      _ = M.adjugate.map φ *ᵥ (φ ∘ z) := funext (φ.map_mulVec _ _)
      _ = _ := by
        rw [← mv]
        change φ.mapMatrix M.adjugate *ᵥ (φ.mapMatrix M *ᵥ v) = φ M.det • v
        rw [RingHom.map_adjugate,mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,
          ← RingHom.map_det]
  refine ⟨b.equivFun.symm (φ ∘ w),?_,?_⟩
  · rw [b.equivFun_symm_apply]
    refine Γ.sum_mem fun i _ => ?_
    change (w i : ℝ) • b i ∈ Γ
    rw [Int.cast_smul_eq_zsmul]
    exact Γ.smul_mem _ (hb i)
  · rw [co,map_smul,norm_smul,Real.norm_eq_abs]
    simp [v]

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.gram_dual
