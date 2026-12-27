import JSP1045.FiniteLeaf
import JSP1045.CosetCount

/-! Lift all maximal atypical subvarieties meeting an affine chart
through a finite-to-one algebraic map. -/
noncomputable section
namespace JSP1045
open AlgebraicGeometry Set Module
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG

variable {G : AGp (Sp ℂ)} {d : G.SemiData} {Y : Set (Points d)}
    {B : Type} [Var B] {F S U : Set B} {j : B → Points d}

def Lifted (d : G.SemiData) (Y : Set (Points d)) (F : Set B) (j : B → Points d) (S : Set B) : Prop :=
  S ⊆ F ∧ ZI S ∧ ZC S ∧ Maximal (Atypical (torsionCoset d) Y) (zcl (j '' S))

namespace Lifted
variable [Fact (ZLC F)]

theorem anti (h : Lifted d Y F j S) (k : Lifted d Y F j U)
    (m : FiniteChart F j) (le : S ⊆ U) : U ⊆ S := by
  have sub := h.2.2.2.2 k.2.2.2.1 (zcl_mono (image_mono le))
  have dim := dimZ_mono sub
  rw [m.dim k.1,m.dim h.1] at dim
  exact (k.2.1.eq_of_dimZ h.2.1.nonempty h.2.2.1 le dim).symm.subset

theorem comp (h : Lifted d Y F j S) (m : FiniteChart F j) :
    Comp (F ∩ j ⁻¹' zcl (j '' S)) S := by
  refine ⟨h.2.1,subset_inter h.1 (fun x hx => subset_zcl (mem_image_of_mem _ hx)),?_⟩
  intro T i st ht
  have dT : dimZ T ≤ dimZ S := by
    rw [← m.dim (ht.trans inter_subset_left),← m.dim h.1]
    exact dimZ_mono (zcl_minimal (image_subset_iff.mpr (fun x hx => (ht hx).2)) zc_zcl)
  exact i.eq_of_dimZ h.2.1.nonempty h.2.2.1 st dT

theorem countable (m : FiniteChart F j) :
    {S | Lifted d Y F j S}.Countable := by
  apply ((countable_maximal_atypical d Y).biUnion (fun W _ =>
    (finite_comp (F ∩ j ⁻¹' W)).countable)).mono
  intro S h
  exact mem_biUnion (show Maximal (Atypical (torsionCoset d) Y) (zcl (j '' S)) from h.2.2.2)
    (show Comp _ S from Lifted.comp h m)

theorem covers {W : Set (Points d)} (h : Maximal (Atypical (torsionCoset d) Y) W)
    (cy : ZC Y) (cf : ZC F) (m : FiniteChart F j)
    (dense : W ⊆ zcl (W ∩ j '' F)) :
    ∃ S, Lifted d Y F j S ∧ zcl (j '' S) = W := by
  have opt := maximal_coset_optimal d cy h
  have cw := opt.zc cy
  let D := F ∩ j ⁻¹' W
  have cd : ZC D := by
    have cv := cw.preimage m.morph
    have e : D = (Subtype.val : F → B) '' (F.domRestrict j ⁻¹' W) := by
      ext b
      exact ⟨fun h => ⟨⟨b,h.1⟩,h.2,rfl⟩,by rintro ⟨b,hb,rfl⟩; exact ⟨b.prop,hb⟩⟩
    rw [e]
    exact cv.image cf.closedImm_val
  have sub : W ⊆ ⋃ S : ↥(components D), zcl (j '' S.val) := by
    refine dense.trans (zcl_minimal ?_ (zc_iUnion fun _ => zc_zcl))
    rintro _ ⟨hw,x,hx,rfl⟩
    obtain ⟨S,hs,p⟩ := exists_mem_comp (show x ∈ D from ⟨hx,hw⟩)
    exact mem_iUnion.mpr ⟨⟨S,mem_components.mpr hs⟩,subset_zcl (mem_image_of_mem j p)⟩
  obtain ⟨S,hs⟩ := opt.irr.subset_iUnion (fun _ => zc_zcl) sub
  have cs := mem_components.mp S.prop
  have eq := (zcl_minimal (image_subset_iff.mpr (fun _ ht => (cs.subset ht).2)) cw).antisymm hs
  exact ⟨S.val,⟨cs.subset.trans inter_subset_left,cs.zi,cs.zc cd,eq.symm ▸ h⟩,eq⟩

end Lifted
end JSP1045
