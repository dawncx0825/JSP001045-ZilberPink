import JSP1045.PrymNearSpan
import JSP1045.PrymPureKernel

/-! Scalar extension of a rational graph given by the image of two
matrices. All kernel and range comparisons are made over ℚ. -/
noncomputable section
set_option maxHeartbeats 290000
namespace JSP1045.Prym.Near
open Matrix Function Module
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
local notation "L" => ℚ_[2]
local notation "ρ" => algebraMap ℚ L

variable {m n k j r : Type} [Fintype m] [Fintype n] [Fintype k] [Fintype j] [Fintype r]

theorem rational_columns (D : Submodule ℚ (m → ℚ)) :
    ∃ (d : ℕ) (i : Matrix m (Fin d) ℚ), Injective i.mulVec ∧ i.mulVecLin.range = D := by
  classical
  let b := Module.finBasis ℚ D
  let f := D.subtype.comp b.equivFun.symm.toLinearMap
  refine ⟨_,LinearMap.toMatrix' f,?_,?_⟩
  · intro x y e
    apply b.equivFun.symm.injective
    apply Subtype.ext
    rw [LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec] at e
    exact e
  · change (Matrix.toLin' (LinearMap.toMatrix' f)).range = _
    rw [Matrix.toLin'_toMatrix']
    exact (LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr
      b.equivFun.symm.surjective)).trans (Submodule.range_subtype _)

lemma image_scalar {i : Matrix m k ℚ} {u : Matrix m j ℚ}
    (h : i.mulVecLin.range ≤ u.mulVecLin.range) :
    (i.map ρ).mulVecLin.range ≤ (u.map ρ).mulVecLin.range := by
  obtain ⟨A,rfl⟩ := mat_range_lift h
  rw [Matrix.map_mul]
  rintro _ ⟨v,rfl⟩
  exact ⟨A.map ρ *ᵥ v,mulVec_mulVec ..⟩

lemma kernel_scalar {i : Matrix m k ℚ} {f : Matrix n k ℚ} {u : Matrix m j ℚ}
    (h : ∀ v, f *ᵥ v = 0 → i *ᵥ v ∈ u.mulVecLin.range)
    (v) (hv : f.map ρ *ᵥ v = 0) :
    i.map ρ *ᵥ v ∈ (u.map ρ).mulVecLin.range := by
  obtain ⟨d,b,_,e⟩ := rational_columns f.mulVecLin.ker
  have c : (i * b).mulVecLin.range ≤ u.mulVecLin.range := by
    rintro _ ⟨x,rfl⟩
    rw [mulVecLin_apply,← mulVec_mulVec]
    exact h _ (show b *ᵥ x ∈ f.mulVecLin.ker from e ▸
      (show b *ᵥ x ∈ b.mulVecLin.range from ⟨x,rfl⟩))
  have x := (mat_exact_scalar ρ b f).mpr (mat_exact_iff.mpr e.symm)
  obtain ⟨y,rfl⟩ := (x v).mp hv
  apply image_scalar c
  exact ⟨y,by rw [mulVecLin_apply,Matrix.map_mul,mulVec_mulVec]⟩

variable {g : (m → ℚ) → (n → ℚ) → Prop}

theorem spanGraph.columns {i : Matrix m k ℚ} {b : Matrix n k ℚ}
    (eq : ∀ v w, g v w ↔ ∃ x, i *ᵥ x = v ∧ b *ᵥ x = w) :
    ∀ v w, (v,w) ∈ spanGraph g ↔ ∃ x, i.map ρ *ᵥ x = v ∧ b.map ρ *ᵥ x = w := by
  classical
  let f := (i.map ρ).mulVecLin.prod (b.map ρ).mulVecLin
  have h : spanGraph g ≤ f.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,v,h,rfl⟩
    obtain ⟨x,rfl,rfl⟩ := (eq _ _).mp h
    exact ⟨ρ ∘ x,Prod.ext (funext ((ρ).map_mulVec i x)).symm (funext ((ρ).map_mulVec b x)).symm⟩
  intro v w
  constructor
  · intro z
    obtain ⟨x,hx⟩ := h z
    exact ⟨x,congrArg Prod.fst hx,congrArg Prod.snd hx⟩
  rintro ⟨x,rfl,rfl⟩
  change f x ∈ spanGraph g
  rw [pi_eq_sum_univ' x,map_sum]
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [map_smul]
  apply Submodule.smul_mem
  let e : k → ℚ := Pi.single a 1
  have one : ρ ∘ e = Pi.single a 1 := by
    ext t
    simp [e,Pi.single_apply,apply_ite]
  rw [← one]
  apply Submodule.subset_span
  exact ⟨_,_,(eq _ _).mpr ⟨e,rfl,rfl⟩,
    Prod.ext (funext ((ρ).map_mulVec i e)).symm (funext ((ρ).map_mulVec b e)).symm⟩

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.spanGraph.columns
#print axioms JSP1045.Prym.Near.kernel_scalar
