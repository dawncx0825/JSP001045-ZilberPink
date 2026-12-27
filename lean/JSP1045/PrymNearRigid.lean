import JSP1045.PrymNearFolding
import JSP1045.PrymDivCentralCart

/-! Rigidity of the split open curve over arbitrary probes. -/
noncomputable section
namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Scheme IdealSheafData Set Function
open OAI.NumberTheory.Transcendence Betti

variable {T : Scheme.{0}} {X Y : SFT T} {L : X.X.Line} {s h : X.X.Raw} (j : Y ⟶ X)
    (D : DoubleCover L (s^2)) (E : DoubleCover (j.hom.lineMap L) ((j.hom.rawMap s)^2))
    (b : Transverse X.π L s h)

lemma closed_meet [IsSeparated X.π] [IsOpenImmersion j.hom]
    (two : IsUnit (2 : (meet E (b.sr.pull j.hom)).Raw))
    (proper : IsProper (node E (b.sr.pull j.hom) ≫ Y.π)) :
    IsClosed (range (j.hom.pt (A := ℂ)) ∩ {x | ¬ IsUnit (s x.support)}) := by
  obtain ⟨I,e⟩ := exists_ideal_line b.sr
  obtain ⟨m,sq⟩ := cart_zero b.sr j.hom E two e
  let n := node E (b.sr.pull j.hom)
  have : IsProper ((n ≫ j.hom) ≫ X.π) := by rw [Category.assoc,j.over];exact proper
  have := IsProper.of_comp (n ≫ j.hom) X.π
  have eq : range (n ≫ j.hom) = range j.hom ∩ I.support := by
    change range (j.hom ∘ node E (b.sr.pull j.hom)) = _
    rw [Set.range_comp,SFT.range_cart_sq sq.flip,I.range_subschemeι,image_preimage_eq_range_inter]
  have a : {x : X.X.pt ℂ | ¬ IsUnit (s x.support)} = pt.support ⁻¹' I.support := by
    ext x
    change ¬ IsUnit (s x.support) ↔ x.support ∈ I.support
    rw [mem_support_iff_stalk_ne_top,e,Ne,Ideal.span_singleton_eq_top]
  rw [j.hom.range_pt_support,a,← preimage_inter,← eq]
  exact (n ≫ j.hom).isClosedMap.isClosed_range.preimage pt.continuous_support

variable [StiffGeometry] [Smooth X.π] [IsProper X.π] [IsOpenImmersion j.hom]
    {B : Type} [TopologicalSpace B] (f : C(B,T.pt ℂ))

theorem rigid_split
    (i : total (X := Y) E (b.sr.pull j.hom) ⟶ total (X := X) D b.sr)
    [IsOpenImmersion i.hom] (sq : IsPullback i.hom E.p D.p j.hom)
    (bd : ∀ x ∉ range j.hom, ¬ IsUnit (s x))
    (two : IsUnit (2 : (meet E (b.sr.pull j.hom)).Raw))
    (proper : IsProper (node E (b.sr.pull j.hom) ≫ Y.π)) :
    ((SFT.anOver T).obj (total (X := Y) E (b.sr.pull j.hom))).Rigid f := by
  have := (D.universal.finite_flat (b.sr.pow 2)).1
  refine StiffTopology.rigid_of_embedding ((SFT.anOver T).map i) i.hom.isEmbedding_pt
    (StiffGeometry.proper (D.p ≫ X.π)) (D.p ≫ X.π).isSeparatedMap_pt ?_
  intro y _
  change CanMove (D.p ≫ X.π).pt (range i.hom.pt) y
  have a : range (i.hom.pt (A := ℂ)) = D.p.pt ⁻¹' range j.hom.pt := by
    rw [i.hom.range_pt_support,j.hom.range_pt_support,SFT.range_cart_sq sq]
    rfl
  erw [a]
  refine split_move D b j.hom.isOpenEmbedding_pt.isOpen_range (closed_meet j E b two proper) ?_ y
  rw [j.hom.range_pt_support]
  exact fun x hx => bd x.support hx

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.rigid_split
