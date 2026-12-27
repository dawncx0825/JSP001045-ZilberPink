import JSP1045.PrymGraphCompress

/-! Test the Hodge comparison on all the generators simultaneously.
There is no need to select a basis or prove constancy of dimensions
of a family of rational presentations. -/
noncomputable section
set_option maxHeartbeats 320000
namespace JSP1045.Prym.Graph
open Matrix Function Module OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
local notation "η" => algebraMap ℚ ℂ
variable {T : Hall} {m l k r : Type} [Fintype m] [Fintype l] [Fintype k] [Fintype r]
    [DecidableEq m] [DecidableEq l] [DecidableEq k]

lemma dim_space (X : Panel 2 T m) (s : T.Mark) (M : Matrix m r T.A) :
    finrank ℂ (subspace X M s) = (M.map (T.eval s)).rank :=
  Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp (X.P s).isUnit)

theorem flexible (X : Panel 2 T m) (Y : Panel 2 T l) (a : Matrix m k ℚ) (j : Matrix l k ℚ)
    (inj : Injective a.mulVec) (ht : Injective (T.eval T.zero))
    (M : Matrix (m ⊕ l) r T.A)
    (base : subspace (X.sum Y) M T.zero = ((fromRows a j).map η).mulVecLin.range)
    (test : ∀ s, Injective (T.eval s) → ((X.sum Y).fiber s).IsSub (subspace (X.sum Y) M s)) :
    Weak X Y a j := by
  have i : Injective (fromRows a j).mulVec :=
    minj_of_mul (A := matFst m l ℚ) (by rwa [matFst_mul_rows])
  have h : (M.map (T.eval T.zero)).rank = Fintype.card k := by
    rw [← dim_space (X.sum Y),base]
    exact (injective_mulVec_iff_rank _).mp (((fromRows a j).injective_mulVec_map_iff η).mpr i)
  obtain ⟨D,d⟩ := compress M ht h
  have eq (s) (hs : Injective (T.eval s)) :
      subspace (X.sum Y) D s = subspace (X.sum Y) M s := by
    unfold subspace
    rw [mulVecLin_mul,mulVecLin_mul,LinearMap.range_comp,LinearMap.range_comp,(d s hs).2]
  refine ⟨D,(d _ ht).1,(eq _ ht).trans base,?_⟩
  intro s hs
  have e : finrank ℂ (subspace (X.sum Y) M s) = Fintype.card k :=
    (dim_space _ _ _).trans ((generic_rank hs ht M).trans h)
  obtain ⟨B,b,bi,be⟩ := (test s hs).defined.exists_minj_range e
  obtain ⟨C,rfl⟩ := isRationalPoint_matrix_iff_range.mp b
  refine ⟨C,(C.injective_mulVec_map_iff η).mp bi,be.trans (eq s hs).symm,?_⟩
  rw [be]
  exact test s hs

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.flexible
