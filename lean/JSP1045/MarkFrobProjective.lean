import JSP1045.MarkFrobSpread
import JSP1045.MarkFrobCompact
import JSP1045.MarkFrobIntegral
import JSP1045.MarkFrobChi

/-! A single arithmetic automorphism of C fixing the prescribed
number field, with the correct cyclotomic character and pure
action on every degree of a smooth projective model. -/
noncomputable section
set_option maxHeartbeats 30000
namespace JSP1045.FrobWeight
open AlgebraicGeometry CategoryTheory IsLocalRing
open OAI.NumberTheory.Transcendence Deep PeriodRelations CycleClass
  EffectivePlaces FinitePlaces.EtaleRealization Arith.Local

lemma act_over {S T U : Scheme.{0}} {X : SFT S} {Y : SFT T} {Z : SFT U}
    {f : S ⟶ T} {g : T ⟶ U} {h : S ⟶ U}
    (a : SFT.Cart f X Y) (b : SFT.Cart g Y Z) (c : SFT.Cart h X Z)
    (e : a.hom ≫ b.hom = c.hom) (σ : S ⟶ S) (hf : σ ≫ f = f) (hh : σ ≫ h = h) :
    (a.act σ hf).hom = (c.act σ hh).hom := by
  apply c.pb.hom_ext
  · rw [c.act_hom,← e,← Category.assoc,a.act_hom]
  · rw [SFT.Cart.over,SFT.Cart.over]

def DyadicPurity : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 2 < p → (etaleQ (res (Qpbar p)) 2).PureFrob p

variable {E : IntermediateField ℚ ℂ} [NumberField E]
    {X : SchFT E} {Y : SchFT ℂ}

omit [NumberField E] in
lemma over_field (σ : ℂ ≃ₐ[E] ℂ) :
    Sp.map σ.toAlgHom.toRingHom ≫ Sp.map E.val.toRingHom = Sp.map E.val.toRingHom := by
  rw [← Sp.map_comp,show σ.toAlgHom.toRingHom.comp E.val.toRingHom = E.val.toRingHom
    from RingHom.ext σ.commutes]

theorem projective_weight [SmoothGeneric] [EtProperBaseChange.{0}]
    (pur : DyadicPurity) (hX : SP X) (a : SFT.Cart (Sp.map E.val.toRingHom) Y X) :
    ∃ (σ : ℂ ≃ₐ[E] ℂ) (q : ℕ), 1 < q ∧ (cyclotomicCharacter ℂ 2 σ.toRingEquiv).val * q = 1 ∧
      ∀ i : ℤ, PureAction q i (Et.pullQ 2 i (a.act _ (over_field σ)).hom) := by
  obtain ⟨D,_,Z,hZ,⟨b⟩⟩ := projective_model hX
  obtain ⟨p,_,n,σ,i,τ,r,hp,hn,e,h,ht,hr⟩ := choose_prime E D
  let w := residue (integers (Qpbar p))
  have h2 : (2 : res (Qpbar p)) ≠ 0 := by
    simpa using (CharP.cast_ne_zero_of_ne_of_prime (res (Qpbar p))
      (Fact.out : Nat.Prime 2) hp.ne')
  have χ := frobenius_character (local_val i) h2 σ.toRingEquiv τ e (w := w) h
  refine ⟨σ,p^n,one_lt_pow₀ (Fact.out : p.Prime).one_lt hn.ne',χ,fun j => ?_⟩
  let t := E.val.toRingHom.comp D.val.toRingHom
  let c := (a.comp b).cast (show _ = Sp.map t from (Sp.map_comp _ _).symm)
  have hs : Sp.map σ.toAlgHom.toRingHom ≫ Sp.map t = Sp.map t := by
    rw [show Sp.map t = _ from Sp.map_comp _ _,← Category.assoc,over_field]
  rw [act_over a b c rfl _ _ hs]
  intro _
  exact compact_pure hZ (local_val i) hp.ne (pur p hp) e hn (w := w) h ht hr c hs j

end JSP1045.FrobWeight
#print axioms JSP1045.FrobWeight.projective_weight
