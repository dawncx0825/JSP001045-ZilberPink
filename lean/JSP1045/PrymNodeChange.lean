import JSP1045.PrymNodeSections

/-! Separation of the entire interior zero divisor survives extension
of the algebraically closed ground field. -/
noncomputable section
set_option maxHeartbeats 125000
namespace JSP1045.Prym.NodeOrbit
open AlgebraicGeometry CategoryTheory Set Scheme SFT
open OAI.NumberTheory.Transcendence

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] {X : SchFT k}
    {Y : SchFT K} {φ : k →+* K} {s c d : X.X.Raw} {B : Set X.X}

private lemma over_zero {L : X.X.Line} (hs : L.Reg s)
    (hf : {x | ¬ IsUnit (s x)}.Finite) (a : Cart (Sp.map φ) Y X)
    (y : Y.ratPt) (hy : y ∈ interiorZeros Y (a.hom.rawMap s) (a.hom ⁻¹' B)) :
    ∃ p ∈ interiorZeros X s B, a.hom.pt y.val = p.val.map φ := by
  have hz : ¬ IsUnit (s (a.hom y.val.support)) :=
    mt (a.hom.isUnit_rawMap _ _).mpr hy.2
  have hc : IsClosed {x | ¬ IsUnit (s x)} := by
    have e : {x | ¬ IsUnit (s x)} = (↑(X.X.unitOpen s) : Set X.X)ᶜ :=
      Set.ext fun x => not_congr hs.mem_unitOpen.symm
    rw [e]
    exact (X.X.unitOpen s).isOpen.isClosed_compl
  obtain ⟨p,hp⟩ := split_finite_closed (X := X) hf hc _ hz
  refine ⟨p,⟨by rw [hp];exact hy.1,by rw [hp];exact hz⟩,?_⟩
  have sr := ((Scheme.pt.surjective_eval_pt_iff X.π p.val).mp
    (by rw [p.property];exact Scheme.pt.surjective_eval_id)).2
  apply Scheme.pt.ext_of_surjective_mapRes X.π sr
  · rw [pt.support_pt,hp]
  · exact p.val.support_map φ
  · rw [pt.pt_map,p.property,Sp.pt_map,RingHom.comp_id]
    exact (a.ratEquiv y).property

theorem Separates.pull {L : X.X.Line} (H : Separates X s c d B) (hs : L.Reg s)
    (hf : {x | ¬ IsUnit (s x)}.Finite) (a : Cart (Sp.map φ) Y X) :
    Separates Y (a.hom.rawMap s) (a.hom.rawMap c) (a.hom.rawMap d) (a.hom ⁻¹' B) := by
  refine ⟨fun x hx => mt (a.hom.isUnit_rawMap _ _).mp (H.van_c _ hx),
    fun x hx => mt (a.hom.isUnit_rawMap _ _).mp (H.van_d _ hx),?_,?_⟩
  · intro y hy
    obtain ⟨p,hp,e⟩ := over_zero hs hf a y hy
    rw [← pt.eval_pt,e,pt.eval_map]
    exact (map_ne_zero_iff φ φ.injective).mpr (H.den p hp)
  · intro y hy z hz hne
    obtain ⟨p,hp,e⟩ := over_zero hs hf a y hy
    obtain ⟨q,hq,f⟩ := over_zero hs hf a z hz
    have ne : p ≠ q := by
      rintro rfl
      exact hne (a.ratEquiv.injective (Subtype.ext (e.trans f.symm)))
    simp only [← pt.eval_pt,e,f,pt.eval_map,← map_mul,← map_sub]
    exact (map_ne_zero_iff φ φ.injective).mpr (H.sep p hp q hq ne)

end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.Separates.pull
