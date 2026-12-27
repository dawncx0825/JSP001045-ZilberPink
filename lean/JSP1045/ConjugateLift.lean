import JSP1045.TwistGroup
import JSP1045.ComplexFamily

/-! The Galois condition on a family of subvarieties follows from
equivariance of the chart and the ambient variety. -/
noncomputable section
namespace JSP1045
open AlgebraicGeometry Set Module
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
variable {G G' : AGp (Sp ℂ)} {d : G.SemiData} {d' : G'.SemiData}
  {B : Type} [Var B] [QForm B] {F F' S : Set B}
  {j : B → Points d} {j' : B → Points d'} {Y : Set (Points d)} {Y' : Set (Points d')}

theorem Lifted.transport (h : Lifted d Y F j S)
    (σ : QGal) (a : Transport d d') (fix : qconj σ '' F ⊆ F')
    (eq : a.e '' Y = Y') (comm : ∀ y ∈ F, a.e (j y) = j' (qconj σ y)) :
    Lifted d' Y' F' j' (qconj σ '' S) := by
  refine ⟨(image_mono h.1).trans fix,conj_zi σ h.2.1,conj_zc σ h.2.2.1,?_⟩
  have e : a.e '' (j '' S) = j' '' (qconj σ '' S) := by
    rw [image_image,image_image]
    exact image_congr (fun y hy => comm y (h.1 hy))
  have k := a.maximal h.2.2.2
  rwa [eq,a.closure,e] at k

theorem Lifted.returns
    (tag : ∀ σ : QGal, (qconj σ '' F ∩ F).Nonempty →
      qconj σ '' F ⊆ F ∧ ∃ a : Transport d d,
        a.e '' Y = Y ∧ ∀ y ∈ F, a.e (j y) = j (qconj σ y))
    (h : Lifted d Y F j S) (σ : QGal) (ne : (qconj σ '' S ∩ F).Nonempty) :
    Lifted d Y F j (qconj σ '' S) := by
  obtain ⟨f,a,e,c⟩ := tag σ (ne.mono (inter_subset_inter_left _ (image_mono h.1)))
  exact h.transport σ a f e c

omit [QForm B] in
theorem Lifted.to_finite [Fact (ZLC F)] {O : Set (Points d)}
    (cy : ZC Y) (cf : ZC F) (m : FiniteChart F j) (op : ZO O) (cov : O ⊆ j '' F)
    (fin : {S | Lifted d Y F j S}.Finite) :
    {W | Maximal (Atypical (torsionCoset d) Y) W ∧ (W ∩ O).Nonempty}.Finite := by
  apply (fin.image (fun S => zcl (j '' S))).subset
  rintro W ⟨h,hw⟩
  have i := (maximal_coset_optimal d cy h).irr
  have dense := (i.subset_zcl_inter op hw).trans (zcl_mono (inter_subset_inter_right _ cov))
  exact Lifted.covers h cy cf m dense

end JSP1045
