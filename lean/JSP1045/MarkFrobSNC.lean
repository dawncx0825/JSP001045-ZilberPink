import JSP1045.MarkFrobPowers
import JSP1045.MarkFrobGeneric
import JSP1045.MarkFrobResidue
import OAI.NumberTheory.Transcendence.Geo.Deligne.BaseChange

/-! A single Frobenius for an arbitrary smooth projective pair over
a number field. Its degree-one boundary quotient is Tate. -/
noncomputable section
set_option maxHeartbeats 26000
namespace JSP1045.FrobWeight
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence Deep PeriodRelations CycleClass

variable {E : IntermediateField ℚ ℂ} {P : SNC E} {Q : SNC ℂ}

lemma fixing_power (a : SnPair.Cart (Sp.map E.val.toRingHom) Q P) (σ : ℂ ≃ₐ[E] ℂ) :
    ∃ m : ℕ, 0 < m ∧ ∀ x ∈ generic Q,
      (a.bar.act _ (over_field (σ^m))).hom ⁻¹' closure {x} = closure {x} := by
  have : IsIso (Sp.map σ.toAlgHom.toRingHom) := sp_iso σ.toRingEquiv
  let f := (a.bar.act _ (over_field σ)).hom
  let g := (a.U.act _ (over_field σ)).hom
  obtain ⟨m,hm,k⟩ := power_fixed (generic_finite Q) f.injective
    (maps_generic (P := Q) f g (a.comm.act _ (over_field σ)).eq)
  have : IsIso (Sp.map (σ^m).toAlgHom.toRingHom) := sp_iso (σ^m).toRingEquiv
  refine ⟨m,hm,fun x hx => ?_⟩
  let b := (a.bar.act _ (over_field (σ^m))).hom
  have hb : b x = x := (act_power a.bar σ m x).trans (k x hx)
  conv => rhs; rw [b.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image,Set.image_singleton,hb]

theorem snc_weight [NumberField E] [SmoothGeneric] [EtProperBaseChange.{0}]
    [LocalEtaleClass] [EtFinite] (pur : DyadicPurity)
    (a : SnPair.Cart (Sp.map E.val.toRingHom) Q P) :
    ∃ (σ : ℂ ≃ₐ[E] ℂ) (q : ℕ), 1 < q ∧ (cyclotomicCharacter ℂ 2 σ.toRingEquiv).val * q = 1 ∧
      PureAction q 1 (Et.pullQ 2 1 (a.bar.act _ (over_field σ)).hom) ∧
      Shift q (Et.pullQ 2 1 Q.j.hom) (Et.pullQ 2 1 (a.U.act _ (over_field σ)).hom) := by
  obtain ⟨σ,hσ⟩ := projective_power_weight pur ⟨inferInstance,inferInstance⟩ a.bar
  obtain ⟨m,hm,hf⟩ := fixing_power a σ
  obtain ⟨q,hq,χ,h⟩ := hσ m hm
  have : IsIso (Sp.map (σ^m).toAlgHom.toRingHom) := sp_iso (σ^m).toRingEquiv
  exact ⟨σ^m,q,hq,χ,h 1,boundary_shift (X := Q.bar) Q.j.hom (generic_compl Q)
    (σ^m).toRingEquiv (a.bar.act _ (over_field (σ^m))).hom (a.U.act _ (over_field (σ^m))).hom
    (SFT.Cart.over _) (a.comm.act _ (over_field (σ^m))).eq χ
    (generic_finite Q) (generic_codim Q) hf⟩

end JSP1045.FrobWeight
#print axioms JSP1045.FrobWeight.snc_weight
