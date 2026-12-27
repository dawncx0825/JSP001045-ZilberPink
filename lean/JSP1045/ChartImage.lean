import JSP1045.ParameterTags

/-! Transport a finite chart to the image of an immersion, without
placing any condition on the extension outside that image. -/
noncomputable section
namespace JSP1045
open Set OAI.AlgebraicGeometry.ZilberPink.AG

variable {B C D : Type} [Var B] [Var C] [Var D]
  {F : Set B} [Fact (ZLC F)] {j : B → D} {i : B → C} [Fact (ZLC (i '' F))]

theorem FiniteChart.image (h : FiniteChart F j) (e : Imm i) {k : C → D}
    (hk : ∀ x ∈ F, k (i x) = j x) : FiniteChart (i '' F) k := by
  have eq : ∀ z : i '' F, ∃ a : F, i a.val = z.val := by
    rintro ⟨_,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  choose a ha using eq
  have ma : Morph a := (e.comp imm_val).morph_of_comp
    (imm_val.morph.congr fun z => (ha z).symm)
  constructor
  · apply (h.morph.comp ma).congr
    intro z
    exact (hk (a z) (a z).property).symm.trans (congrArg k (ha z))
  · intro d
    apply ((h.fibres d).image i).subset
    rintro _ ⟨⟨x,hx,rfl⟩,hd⟩
    exact ⟨x,⟨hx,(hk x hx).symm.trans hd⟩,rfl⟩

end JSP1045
