import JSP1045.PrymGraphOpenRank
import OAI.NumberTheory.Transcendence.Shared.Rank

/-! Select a single set of independent generators from an arbitrary
finite presentation. The selection remains a basis at every injective
evaluation, by comparison of minors. -/
noncomputable section
set_option maxHeartbeats 310000
namespace JSP1045.Prym.Graph
open Matrix Function Module OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
variable {T : Hall} {m k r : Type} [Fintype m] [Fintype k] [Fintype r] [DecidableEq k]

lemma generic_rank {s t : T.Mark} (hs : Injective (T.eval s)) (ht : Injective (T.eval t))
    (M : Matrix m r T.A) : (M.map (T.eval s)).rank = (M.map (T.eval t)).rank := by
  have e (d : ℕ) : d ≤ (M.map (T.eval s)).rank ↔ d ≤ (M.map (T.eval t)).rank := by
    rw [le_rank_iff_minor,le_rank_iff_minor]
    apply exists_congr
    intro i
    apply exists_congr
    intro j
    have a := (map_ne_zero_iff (T.eval s) hs (x := (M.submatrix i j).det)).trans
      (map_ne_zero_iff (T.eval t) ht).symm
    rw [RingHom.map_det,RingHom.map_det] at a
    exact a
  exact le_antisymm ((e _).mp le_rfl) ((e _).mpr le_rfl)

theorem compress (M : Matrix m r T.A) (ht : Injective (T.eval T.zero))
    (h : (M.map (T.eval T.zero)).rank = Fintype.card k) :
    ∃ D : Matrix m k T.A, ∀ s, Injective (T.eval s) →
      Injective (D.map (T.eval s)).mulVec ∧
      (D.map (T.eval s)).mulVecLin.range = (M.map (T.eval s)).mulVecLin.range := by
  obtain ⟨i,j,e⟩ := (M.map (T.eval T.zero)).exists_submatrix_det_ne_zero h.ge
  let D := M.submatrix id j
  have hD : (D.map (T.eval T.zero)).rank = Fintype.card k := by
    refine le_antisymm (rank_le_card_width _) ?_
    exact le_rank_of_submatrix_det_ne_zero (M := D.map (T.eval T.zero)) (f := i) (g := id) e
  refine ⟨D,fun s hs => ?_⟩
  have d := (generic_rank hs ht D).trans hD
  refine ⟨(injective_mulVec_iff_rank _).mpr d,?_⟩
  apply Submodule.eq_of_le_of_finrank_le
  · rw [range_mulVecLin,range_mulVecLin]
    apply Submodule.span_mono
    rintro _ ⟨x,rfl⟩
    exact ⟨j x,rfl⟩
  exact ((generic_rank hs ht M).trans (h.trans d.symm)).le

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.compress
