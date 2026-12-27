import JSP1045.PrymNearFold
import JSP1045.PrymNodeProper

/-! Apply the gluing criterion for motions to the analytic points of a
split double cover. -/
noncomputable section
namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Scheme IdealSheafData Set Function
open OAI.NumberTheory.Transcendence Betti

variable {X T : Scheme.{0}} {L : X.Line} {s h : X.Raw} {π : X ⟶ T}
    (D : DoubleCover L (s^2)) (hs : L.Reg s)

lemma meet_pt (x : X.pt ℂ) :
    ¬ IsUnit (s x.support) ↔ (bottom D hs).pt x = (top D hs).pt x := by
  have h : IsUnit (s x.support) ↔ x.eval s ≠ 0 :=
    (isUnit_map_iff x.evalOs _).symm.trans isUnit_iff_ne_zero
  have a : (D.p.pt ((bottom D hs).pt x)) = D.p.pt ((top D hs).pt x) := by
    rw [← pt.pt_comp,← pt.pt_comp,bottom_p,top_p]
  have b : ((bottom D hs).pt x).eval D.y = -(x.eval s) := by
    rw [pt.eval_pt,bottom_y,map_neg]
  have c : ((top D hs).pt x).eval D.y = x.eval s := by rw [pt.eval_pt,top_y]
  rw [h,not_not]
  constructor
  · intro hx
    apply D.universal.pt_ext _ _ a
    rw [b,c,hx,neg_zero]
  · intro q
    rw [q,c] at b
    exact Anti.no_two _ b

lemma sheet_union (y : D.Y.pt ℂ) :
    y ∈ range (bottom D hs).pt ∨ y ∈ range (top D hs).pt := by
  let x := D.p.pt y
  have a : D.p.pt y = D.p.pt ((top D hs).pt x) := by rw [← pt.pt_comp,top_p]; rfl
  rcases D.universal.pt_alternative _ _ a with e|e
  · exact .inr ⟨x,e.symm⟩
  exact .inl ⟨x,e.symm⟩

lemma moves_nodes [AnalyticMoves] [Smooth π]
    (b : Transverse π L s h) (x : X.pt ℂ) :
    CanMove π.pt {p | ¬ IsUnit (s p.support)} x := by
  obtain ⟨I,e⟩ := exists_ideal_line b.sr
  let J := fun _ : Unit => I
  have a : π.SNCAt x.support J := by
    by_cases hx : IsUnit (s x.support)
    · apply Scheme.Hom.SNCAt.of_inactive _ (π.smoothAt _)
      intro i
      change x.support ∉ I.support
      rwa [mem_support_iff_stalk_ne_top,e,Ne,not_not,Ideal.span_singleton_eq_top]
    exact Scheme.Hom.SNCAt.of_coord
      (fun _ => (fg_line b.sr e).fgAt _) (b.simple _ hx).2 (e := Subtype.val)
      Subtype.val_injective (fun _ => e _)
  apply (a.canMove (fun t => t ())).congr (Filter.EventuallyEq.refl _ _)
  exact Filter.Eventually.of_forall fun y => by
    change y.support ∈ I.support ↔ ¬ IsUnit (s y.support)
    rw [mem_support_iff_stalk_ne_top,e,Ne,Ideal.span_singleton_eq_top]

lemma split_move [AnalyticMoves] [Smooth π] (b : Transverse π L s h)
    {U : Set (X.pt ℂ)} (op : IsOpen U)
    (closed : IsClosed (U ∩ {x | ¬ IsUnit (s x.support)}))
    (sub : Uᶜ ⊆ {x | ¬ IsUnit (s x.support)}) (y : D.Y.pt ℂ) :
    CanMove (D.p ≫ π).pt (D.p.pt ⁻¹' U) y := by
  have := (D.universal.finite_flat (b.sr.pow 2)).1
  have a : IsClosedImmersion ((top D b.sr) ≫ D.p) := by rw [top_p];infer_instance
  have := IsClosedImmersion.of_comp (top D b.sr) D.p
  have := (excision D b.sr).closed
  exact fold_move π.pt D.p.pt (bottom D b.sr).pt (top D b.sr).pt
    D.p.continuous_pt (bottom D b.sr).continuous_pt (top D b.sr).continuous_pt
    (fun x => by rw [← pt.pt_comp,bottom_p]; rfl) (fun x => by rw [← pt.pt_comp,top_p]; rfl)
    (bottom D b.sr).isClosedEmbedding_pt.isClosed_range (top D b.sr).isClosedEmbedding_pt.isClosed_range
    (sheet_union D b.sr) op closed sub (meet_pt D b.sr) y (moves_nodes b _)

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.split_move
