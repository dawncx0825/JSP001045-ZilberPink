import OAI.AlgebraicGeometry.ZilberPink.Transfer.Optimality

/-! Fixed ambient variety. Maximality is over all special witnesses. -/
noncomputable section
namespace JSP1045
open Set OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
variable {S : Type} [Var S] {sp : Set S → Prop} {Y Z : Set S}

def Atypical (sp : Set S → Prop) (Y Z : Set S) : Prop :=
  ∃ T : Set S, sp T ∧ AG.Comp (Y ∩ T) Z ∧
    dimZ Y + dimZ T < dimZ Z + dimZ (Set.univ : Set S)

theorem maximalOptimal (hs : SpecialSpec sp) (hY : ZC Y)
    (h : Maximal (Atypical sp Y) Z) : Optimal sp Y Z := by
  obtain ⟨T,hT,hcomp,ht⟩ := h.1
  have hz : Z ⊆ Y := hcomp.subset.trans inter_subset_left
  have hc := hcomp.zc (hY.inter (hs.closed _ hT))
  have ha : amplitude sp Z ≤ dimZ T :=
    dimZ_mono (hs.minimal hT (hcomp.subset.trans inter_subset_right))
  refine ⟨hcomp.zi, by rw [hc.zcl_eq, inter_eq_left.mpr hz], ?_⟩
  intro W hW hw hZW
  have hwY : W ⊆ Y := by rw [← hw]; exact inter_subset_right
  obtain ⟨A, hA, hWA⟩ :=
    hW.exists_comp (subset_inter hwY (subset_specialClosure sp (Z := W)))
  by_contra! hbad
  have hdim := dimZ_mono hWA
  have hlt : dimZ Y + dimZ (specialClosure sp W) < dimZ A + dimZ (Set.univ : Set S) := by
    change dimZ Y + amplitude sp W < _
    omega
  exact hZW.2 (hWA.trans (h.2 ⟨_,hs.sp hW,hA,hlt⟩ (hZW.1.trans hWA)))

end JSP1045
