import OAI.AlgebraicGeometry.ZilberPink.AG.QConj
import JSP1045.Spread

/-! Dimension of a conjugate. The support calculation follows OpenAI/math
AG/QConj.lean, zcontinuous_qconj (Apache-2.0). -/
noncomputable section
namespace JSP1045
open CategoryTheory AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG

variable {X : Type} [Var X] [QForm X]



private def twist (σ : QGal) : (model X).X ⟶ (model X).X :=
  (qcart X).pb.lift (qcart X).hom
    ((model X).π ≫ Sp.map (σ⁻¹).toAlgHom.toRingHom) (by
      rw [SFT.Cart.over, Category.assoc, ← Sp.map_comp]
      congr 2
      exact (RingHom.ext (fun a => (σ⁻¹).commutes a)).symm)

private lemma twist_supp (σ : QGal) :
    supp ∘ qconj (X := X) σ = twist σ ∘ supp := by
  ext x
  have e : (points X (qconj σ x)).val =
      ((twist σ).pt (points X x).val).map σ.toAlgHom.toRingHom := by
    apply (qcart X).pb.pt_ext
    · rw [← qpoints_val, qpoints_qconj, Scheme.pt.pt_map, ← Scheme.pt.pt_comp,
        twist, IsPullback.lift_fst, qpoints_val]
    · rw [Scheme.pt.pt_map, ← Scheme.pt.pt_comp, twist, IsPullback.lift_snd,
        Scheme.pt.pt_comp, (points X x).property, (points X _).property, Sp.map_pt]
      simp
      exact congrArg Sp.pt (RingHom.ext (fun a => (σ.apply_symm_apply a).symm))
  simp only [Function.comp_apply, supp, e, Scheme.pt.support_map, Scheme.pt.support_pt]

private lemma twist_inv (σ : QGal) :
    twist (X := X) σ ≫ twist σ⁻¹ = 𝟙 _ := by
  apply (qcart X).pb.hom_ext
  · simp [twist]
  · simp [twist, ← Sp.map_comp]
    convert Category.comp_id (model X).π using 2
    rw [← Sp.map_id]
    congr 1
    ext x
    simp

private def twisted (σ : QGal) : (model X).X ≃ₜ (model X).X where
  toFun := twist σ
  invFun := twist σ⁻¹
  left_inv x := by rw [← Scheme.Hom.comp_apply, twist_inv]; rfl
  right_inv x := by
    have h := twist_inv (X := X) σ⁻¹
    rw [inv_inv] at h
    rw [← Scheme.Hom.comp_apply, h]; rfl
  continuous_toFun := (twist σ).continuous
  continuous_invFun := (twist σ⁻¹).continuous

theorem dimZ_conj (σ : QGal) (W : Set X) : dimZ (qconj σ '' W) = dimZ W := by
  have e : schClosure (qconj σ '' W) = twisted σ '' schClosure W := by
    change closure (supp '' (qconj σ '' W)) = twisted σ '' closure (supp '' W)
    rw [Homeomorph.image_closure, image_image, image_image]
    exact congrArg (fun g => closure (g '' W)) (twist_supp σ)
  unfold dimZ
  rw [e, ← ((twisted σ).image (schClosure W)).isHomeomorph.topologicalKrullDim_eq]

end JSP1045
