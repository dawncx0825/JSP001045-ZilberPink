import JSP1045.PrymDivGraphPanel

/-! An elementary criterion on Hodge filtrations of curves. A rational
subspace containing W₁ is automatically a subobject, and the graph
of a map out of this subspace only needs tests on W₀, W₁ and F¹. -/
noncomputable section
namespace JSP1045.Prym.Graph
open Matrix Function OAI.NumberTheory.Transcendence Groups
local notation "η" => algebraMap ℚ ℂ
variable {n m k : Type} [Fintype n] [Fintype m] [Fintype k]
    [DecidableEq n] [DecidableEq m] [DecidableEq k]
    {X : MHS m} {Y : MHS n}

private theorem bounds (lo : X.F 0 = ⊤) (hi : X.F 2 = ⊥)
    {i : ℤ × ℤ} (h : X.piece i ≠ ⊥) :
    (0 ≤ i.1 ∧ i.1 < 2) ∧ (0 ≤ i.2 ∧ i.2 < 2) := by
  have hlo : conjSub (X.F 0) = ⊤ := by rw [lo, OrderIso.map_top]
  have hhi : conjSub (X.F 2) = ⊥ := by rw [hi, OrderIso.map_bot]
  exact ⟨X.opposed.piece_fst_mem lo hi h,
    X.opposed.swap.piece_fst_mem hlo hhi (mt (X.opposed.swap_piece_eq_bot i.1 i.2).mp h)⟩

theorem scalar_mod (lo : X.F 0 = ⊤) (hi : X.F 2 = ⊥) (t : HT) (v : m → ℂ) :
    (X.action t).val *ᵥ v - hodgeChar (1,1) t • v ∈ X.W 1 := by
  refine X.exhausts.induction
    (motive := fun v => (X.action t).val *ᵥ v - hodgeChar (1,1) t • v ∈ X.W 1)
    v ?_ ?_
  · intro i x hx
    rw [X.hodgeSpace_eq] at hx
    rw [X.action_mulVec t hx]
    by_cases h : X.piece i = ⊥
    · rw [h, Submodule.mem_bot] at hx
      simp [hx]
    have b := bounds lo hi h
    by_cases he : i = (1,1)
    · simp [he]
    have a : i.1 + i.2 ≤ 1 := by
      by_contra! hlt
      exact he (Prod.ext (by dsimp; omega) (by dsimp; omega))
    have w := X.opposed.monoW a (X.piece_le_W _ hx)
    exact sub_mem (Submodule.smul_mem _ _ w) (Submodule.smul_mem _ _ w)
  · intro x y hx hy
    rw [mulVec_add,smul_add,add_sub_add_comm]
    exact add_mem hx hy

theorem upper_sub (lo : X.F 0 = ⊤) (hi : X.F 2 = ⊥)
    (S : Submodule ℂ (m → ℂ)) (rat : DefinedOver ℚ (SetLike.coe S))
    (le : X.W 1 ≤ S) : X.IsSub S := by
  refine MHS.isSub_iff.mpr ⟨rat,fun t v hv => ?_⟩
  simpa using add_mem (le (scalar_mod lo hi t v)) (S.smul_mem (hodgeChar (1,1) t) hv)

theorem weights (lo : X.F 0 = ⊤) (hi : X.F 2 = ⊥) :
    X.W (-1) = ⊥ ∧ X.W 2 = ⊤ := by
  constructor
  · apply bot_unique
    rw [X.W_eq]
    refine iSup₂_le fun i he => ?_
    change i.1 + i.2 ≤ -1 at he
    by_contra h
    have := bounds lo hi (show X.piece i ≠ ⊥ from fun e => h e.le)
    omega
  · apply top_unique
    rw [← X.iSup_piece]
    refine iSup_le fun i => ?_
    by_cases h : X.piece i = ⊥
    · rw [h]; exact bot_le
    have := bounds lo hi h
    exact (X.piece_le_W i).trans (X.opposed.monoW (by omega))

theorem hodge (x₀ : X.F 0 = ⊤) (x₂ : X.F 2 = ⊥)
    (y₀ : Y.F 0 = ⊤) (y₂ : Y.F 2 = ⊥)
    (i : Matrix m k ℚ) (j : Matrix n k ℚ) (mono : Injective i.mulVec)
    (large : X.W 1 ≤ (i.map η).mulVecLin.range)
    (w₀ : ∀ v, i.map η *ᵥ v ∈ X.W 0 → j.map η *ᵥ v ∈ Y.W 0)
    (w₁ : ∀ v, i.map η *ᵥ v ∈ X.W 1 → j.map η *ᵥ v ∈ Y.W 1)
    (f₁ : ∀ v, i.map η *ᵥ v ∈ X.F 1 → j.map η *ᵥ v ∈ Y.F 1) :
    (X.sum Y).IsSub ((fromRows i j).map η).mulVecLin.range := by
  have rat : IsRationalPoint ℚ (i.map η) := isRationalPoint_matrix_iff_range.mpr ⟨_,rfl⟩
  have h := upper_sub x₀ x₂ _ rat.definedOver_range large
  have inj := (i.injective_mulVec_map_iff η).mpr mono
  let D := X.comap rat inj h
  suffices u : D.IsHom (X.sum Y) ((fromRows i j).map η) from u.range
  have eq : (fromRows i j).map η = fromRows (i.map η) (j.map η) := by
    ext a z; cases a <;> rfl
  refine ⟨isRationalPoint_matrix_iff_range.mpr ⟨_,rfl⟩,?_,?_⟩
  · rintro w _ ⟨v,hv,rfl⟩
    change i.map η *ᵥ v ∈ X.W w at hv
    rw [eq,MHS.sum_W,sumSub_inf,Submodule.mem_inf,Submodule.mem_comap,
      Submodule.mem_comap,mulVecLin_apply,mulVecLin_apply,mulVecLin_apply,
      mulVec_mulVec,mulVec_mulVec,matFst_mul_rows,matSnd_mul_rows]
    refine ⟨hv,?_⟩
    by_cases hw : w ≤ -1
    · have z := X.opposed.monoW hw hv
      rw [(weights x₀ x₂).1,Submodule.mem_bot] at z
      rw [show v = 0 from inj (z.trans (mulVec_zero _).symm),mulVec_zero]
      exact zero_mem _
    by_cases hw' : 2 ≤ w
    · exact Y.opposed.monoW hw' (by rw [(weights y₀ y₂).2]; trivial)
    rcases (show w = 0 ∨ w = 1 by omega) with rfl|rfl
    · exact w₀ v hv
    exact w₁ v hv
  · rintro p _ ⟨v,hv,rfl⟩
    change i.map η *ᵥ v ∈ X.F p at hv
    rw [eq,MHS.sum_F,sumSub_inf,Submodule.mem_inf,Submodule.mem_comap,
      Submodule.mem_comap,mulVecLin_apply,mulVecLin_apply,mulVecLin_apply,
      mulVec_mulVec,mulVec_mulVec,matFst_mul_rows,matSnd_mul_rows]
    refine ⟨hv,?_⟩
    by_cases hp : 2 ≤ p
    · have z := X.opposed.antiF hp hv
      rw [x₂,Submodule.mem_bot] at z
      rw [show v = 0 from inj (z.trans (mulVec_zero _).symm),mulVec_zero]
      exact zero_mem _
    by_cases hp' : p ≤ 0
    · exact Y.opposed.antiF hp' (by rw [y₀]; trivial)
    obtain rfl : p = 1 := by omega
    exact f₁ v hv

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.hodge
