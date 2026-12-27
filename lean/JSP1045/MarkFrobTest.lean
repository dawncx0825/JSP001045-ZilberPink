import JSP1045.MarkFrobSNC
import JSP1045.MarkFrobGeometric

/-! Weight test for every marked Hall point of every SNC family.
All remaining inputs are uniform comparison and purity theorems. -/
noncomputable section
set_option maxHeartbeats 31000
namespace JSP1045.FrobWeight
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence Deep PeriodRelations CycleClass
  PeriodBounds MarkedSystems Arith.Local

variable {H : Hall} (P : SNC H.A)

lemma chart_character {x : H.Pt} {E : IntermediateField ℚ ℂ} {q : ℕ}
    (σ : ℂ ≃ₐ[E] ℂ) (hx : ∀ a, x a ∈ E)
    (χ : (cyclotomicCharacter ℂ 2 σ.toRingEquiv).val * q = 1) :
    let g := H.carrier (x := x) (y := x) σ.toAlgHom.toRingHom
      (fun a => σ.commutes ⟨_,hx a⟩)
    ‖stdEmbInt 2 (H.chi 2 g.path).val‖^2 = (q:ℝ)^(-2:ℤ) := by
  let := PeriodSystems.TateCharacter.Theory.holds
  have hσ : ∀ a, σ.toRingEquiv.toRingHom (x a) = x a := fun a => σ.commutes ⟨_,hx a⟩
  change ‖stdEmbInt 2 (H.chi 2 (H.via (x := x) (y := x) σ.toRingEquiv.toRingHom
    hσ)).val‖^2 = _
  rw [H.chi_via 2 σ.toRingEquiv hσ]
  have e := congrArg (stdEmbInt 2) χ
  rw [map_mul,map_natCast,map_one] at e
  rw [← inv_eq_of_mul_eq_one_left e,norm_inv,Complex.norm_natCast]
  norm_num

theorem geometric_of [SmoothGeneric] [EtProperBaseChange.{0}]
    [LocalEtaleClass] [EtFinite] (pur : DyadicPurity) : GeometricTest P := by
  intro s E fd hx
  have : NumberField E := @NumberField.mk _ _ inferInstance fd
  let t := (H.loc s).toRingHom.codRestrict E hx
  let Q := P.baseChange (Sp.map t)
  let c := P.cart (Sp.map t)
  let d := Q.cart (Sp.map E.val.toRingHom)
  obtain ⟨σ,q,hq,χ,hb,hu⟩ := snc_weight pur d
  have eq : Sp.map E.val.toRingHom ≫ Sp.map t = Sp.map (H.loc s).toRingHom := by
    rw [← Sp.map_comp]; rfl
  let b := (d.comp c).cast eq
  let g := H.carrier (x := H.loc s) (y := H.loc s) σ.toAlgHom.toRingHom
      (fun a => σ.commutes ⟨_,hx a⟩)
  refine ⟨σ,q,hq,chart_character σ hx χ,_,_,b.U,b.bar,_,b.comm,?_,?_⟩
  · have he := act_over d.bar c.bar b.bar rfl _ (over_field σ) g.comm
    rw [he] at hb
    intro _
    exact hb
  · have he := act_over d.U c.U b.U rfl _ (over_field σ) g.comm
    rw [he] at hu
    exact hu

end JSP1045.FrobWeight
#print axioms JSP1045.FrobWeight.geometric_of
