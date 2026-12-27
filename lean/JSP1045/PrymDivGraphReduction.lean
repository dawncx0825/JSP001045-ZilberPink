import JSP1045.PrymDivGraphHodge
import JSP1045.PrymSpanCoordinates

/-! Weight tests on the rational Prym coordinates, and a single
Hodge test before the clock shear. -/
noncomputable section
set_option maxHeartbeats 390000
namespace JSP1045.Prym.Graph
open Matrix Function OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
local notation "η" => algebraMap ℚ ℂ
variable {l n m k : Type} [Fintype l] [Fintype n] [Fintype m] [Fintype k]
    [DecidableEq l] [DecidableEq n] [DecidableEq m] [DecidableEq k]

omit [Fintype n] [DecidableEq n] in
private lemma full_test (M : Matrix n l ℚ) (S : Submodule ℂ (n → ℂ))
    (h : ∀ x, η ∘ (M *ᵥ x) ∈ S) (y) : M.map η *ᵥ y ∈ S := by
  rw [pi_eq_sum_univ' y,mulVec_sum]
  refine Submodule.sum_mem _ (fun i _ => ?_)
  rw [mulVec_smul]
  apply Submodule.smul_mem
  have e : η ∘ (Pi.single i 1 : l → ℚ) = Pi.single i 1 := by
    ext j; simp [Pi.single_apply,apply_ite]
  rw [← e,← funext ((η).map_mulVec M _)]
  exact h _

omit [DecidableEq n] in
private lemma kernel_test (M : Matrix n l ℚ) (S : Submodule ℂ (l → ℂ))
    (h : ∀ x, M *ᵥ x = 0 → η ∘ x ∈ S) :
    (M.map η).mulVecLin.ker ≤ S := by
  obtain ⟨d,b,_,e⟩ := Near.rational_columns M.mulVecLin.ker
  have c := (mat_exact_scalar η b M).mpr (mat_exact_iff.mpr e.symm)
  rw [mat_exact_iff.mp c]
  rintro _ ⟨x,rfl⟩
  exact full_test b S (fun x => h _ ((mat_exact_iff.mpr e.symm) _ |>.mpr ⟨x,rfl⟩)) x

theorem reduction {X : MHS m} {Y : MHS n}
    (x₀ : X.F 0 = ⊤) (x₂ : X.F 2 = ⊥)
    (y₀ : Y.F 0 = ⊤) (y₂ : Y.F 2 = ⊥)
    (A : Matrix l l ℚ) (i : Matrix l k ℚ) (j : Matrix n k ℚ) (L : Matrix m l ℚ)
    (mono : Injective i.mulVec) (lift : Injective L.mulVec) (sq : A * A = 0)
    (zero : X.W 0 = (A.map η).mulVecLin.range.map (L.map η).mulVecLin)
    (one : X.W 1 = (A.map η).mulVecLin.ker.map (L.map η).mulVecLin)
    (F : Submodule ℂ (l → ℂ))
    (flag : ∃ c : ℂ, ∀ z, z ∈ X.F 1 ↔
      ∃ x ∈ F, L.map η *ᵥ (x - c • (A.map η *ᵥ x)) = z)
    (large : A.mulVecLin.ker ≤ i.mulVecLin.range)
    (shear : ∀ x, ∃ y, i *ᵥ y = A *ᵥ (i *ᵥ x) ∧ j *ᵥ y = 0)
    (w₀ : ∀ x, i *ᵥ x ∈ A.mulVecLin.range → η ∘ (j *ᵥ x) ∈ Y.W 0)
    (w₁ : ∀ x, A *ᵥ (i *ᵥ x) = 0 → η ∘ (j *ᵥ x) ∈ Y.W 1)
    (f₁ : ∀ x, i.map η *ᵥ x ∈ F → j.map η *ᵥ x ∈ Y.F 1) :
    (X.sum Y).IsSub ((fromRows (L*i) j).map η).mulVecLin.range := by
  have il := (L.injective_mulVec_map_iff η).mpr lift
  have ii := (i.injective_mulVec_map_iff η).mpr mono
  have big : (A.map η).mulVecLin.ker ≤ (i.map η).mulVecLin.range := by
    refine kernel_test A _ ?_
    intro x hx
    obtain ⟨t,ht⟩ := large (show x ∈ A.mulVecLin.ker from hx)
    change i *ᵥ t = x at ht
    exact ⟨η ∘ t,by rw [mulVecLin_apply,← funext ((η).map_mulVec i t),ht];rfl⟩
  have cover := ((mat_range_le_ker A A).mpr sq).trans large
  obtain ⟨D,hd⟩ := mat_range_lift cover
  have kill : j * (D * i) = 0 := by
    apply mulVec_injective
    funext x
    obtain ⟨y,hy,hz⟩ := shear x
    have eq : (D * i) *ᵥ x = y := mono (by rw [mulVec_mulVec,← Matrix.mul_assoc,hd,← mulVec_mulVec,← hy])
    rw [← mulVec_mulVec,eq,hz,zero_mulVec]
  refine hodge x₀ x₂ y₀ y₂ _ j (minj_mul lift mono) ?_ ?_ ?_ ?_
  · rw [one]
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨v,rfl⟩ := big hx
    exact ⟨v,by rw [mulVecLin_apply,Matrix.map_mul,← mulVec_mulVec];rfl⟩
  · intro x hx
    rw [zero,Matrix.map_mul,← mulVec_mulVec] at hx
    obtain ⟨_,⟨v,rfl⟩,e⟩ := hx
    have ex : D.map η *ᵥ v = x := ii (by rw [mulVec_mulVec,← Matrix.map_mul,hd]; exact il e)
    rw [← ex,mulVec_mulVec,← Matrix.map_mul]
    apply full_test
    intro u
    rw [← mulVec_mulVec]
    exact w₀ _ ⟨u,by rw [mulVecLin_apply,mulVec_mulVec,hd]⟩
  · intro x hx
    rw [one,Matrix.map_mul,← mulVec_mulVec] at hx
    obtain ⟨v,hv,e⟩ := hx
    have h : ((A*i).map η).mulVecLin.ker ≤ (Y.W 1).comap (j.map η).mulVecLin := by
      refine kernel_test (A*i) _ fun u hu => ?_
      rw [Submodule.mem_comap,mulVecLin_apply,← funext ((η).map_mulVec j u)]
      exact w₁ _ ((mulVec_mulVec ..).trans hu)
    change x ∈ (Y.W 1).comap (j.map η).mulVecLin
    apply h
    rw [LinearMap.mem_ker,mulVecLin_apply,Matrix.map_mul,← mulVec_mulVec,← il e]
    exact hv
  · intro x hx
    obtain ⟨c,hc⟩ := flag
    rw [Matrix.map_mul,← mulVec_mulVec] at hx
    obtain ⟨v,hv,e⟩ := (hc _).mp hx
    have u := il e
    have n : A.map η *ᵥ (i.map η *ᵥ x) = A.map η *ᵥ v := by
      rw [← u,mulVec_sub,mulVec_smul,mulVec_mulVec,← Matrix.map_mul,sq,
        Matrix.map_zero _ (map_zero _),zero_mulVec,smul_zero,sub_zero]
    have d : i.map η *ᵥ (x + c • ((D * i).map η *ᵥ x)) = v := by
      rw [mulVec_add,mulVec_smul,mulVec_mulVec,← Matrix.map_mul,← Matrix.mul_assoc,hd,
        Matrix.map_mul,← mulVec_mulVec,n,← u,sub_add_cancel]
    have a := f₁ (x + c • ((D * i).map η *ᵥ x)) (by rw [d]; exact hv)
    rwa [mulVec_add,mulVec_smul,mulVec_mulVec,← Matrix.map_mul,kill,
      Matrix.map_zero _ (map_zero _),zero_mulVec,smul_zero,add_zero] at a

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.reduction
