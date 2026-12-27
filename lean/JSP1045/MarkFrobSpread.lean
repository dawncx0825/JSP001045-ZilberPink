import OAI.NumberTheory.Transcendence.Geo.Limit.Approximation
import OAI.NumberTheory.Transcendence.Geo.Spread.CellExamples
import OAI.NumberTheory.Transcendence.Geo.Limit.Formal
import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Cohomology

/-! Spread any smooth projective scheme over a field to a
smooth projective scheme over a finitely generated ring. -/
noncomputable section
namespace JSP1045.FrobWeight
open AlgebraicGeometry CategoryTheory Filter
open OAI.NumberTheory.Transcendence Spread PeriodRelations.CycleClass

private theorem projective_stage {I : Type} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    (S : Tower (WithTop I)) [S.Good] (X : SFT (S.obj ⊤)) (fp : IsFP X.π)
    (hs : Smooth X.π) (hp : IsProjective X.π) :
    ∀ᶠ i : I in atTop, ∃ Y : SFT (S.obj ↑i),
      Smooth Y.π ∧ IsProjective Y.π ∧ Nonempty (SFT.Cart (S.map le_top) X Y) := by
  obtain ⟨c,x,⟨u⟩⟩ := (spread_obj S X fp).exists
  refine From.start c (((u.spread @Smooth hs).and
    (u.spread @IsProjective hp)).from_scope.mono fun i hci h => ?_)
  exact ⟨x.val (Scope.of i hci),(h ⊥).1,(h ⊥).2,
    ⟨u.cart (i := Scope.of i hci) le_top⟩⟩

theorem projective_model {k : Type} [Field k] {X : SchFT k} (h : SP X) :
    ∃ (D : Subalgebra ℤ k) (_ : Algebra.FiniteType ℤ D) (Y : SchFT D),
      SP Y ∧ Nonempty (SFT.Cart (Sp.map D.val.toRingHom) X Y) := by
  obtain ⟨s,Y,hs,hp,a⟩ := (projective_stage (RingTower.fg ℤ k).spec X (sft_fp X) h.1 h.2).exists
  exact ⟨Algebra.adjoin ℤ (s : Set k),RingTower.finiteType_fg ℤ k s,Y,⟨hs,hp⟩,a⟩

end JSP1045.FrobWeight
#print axioms JSP1045.FrobWeight.projective_model
