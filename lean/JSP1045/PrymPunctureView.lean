import JSP1045.PrymNearRho
/-! Realize an open part of the special fiber as a cut, recording the
pointwise action needed for equivariance of the cut comparison. -/
noncomputable section
namespace JSP1045.Prym.Near
open Set Filter Topology
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {p : C(X,ℂ)}
    {N : Set X}

theorem as_puncture (f : Y → fiber p 0) (hf : IsEmbedding f)
    (hs : ∀ x : fiber p 0, x ∉ range f → x.val ∈ N) :
    ∃ D ⊆ N, ∃ v : Y ≃ₜ punct p D, ∀ z, (v z).val = (f z).val := by
  let g : Y → X := Subtype.val ∘ f
  let D := fiber p 0 \ range g
  have e : range g = punct p D := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨(f z).prop,fun h => h.2 ⟨_,rfl⟩⟩
    · exact fun h => Classical.byContradiction fun hn => h.2 ⟨h.1,hn⟩
  refine ⟨D,?_,((IsEmbedding.subtypeVal.comp hf).toHomeomorph.trans
    (Homeomorph.setCongr e)),fun _ => rfl⟩
  intro x hx
  apply hs ⟨x,hx.1⟩
  rintro ⟨z,hz⟩
  exact hx.2 ⟨z,congrArg Subtype.val hz⟩

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.as_puncture
