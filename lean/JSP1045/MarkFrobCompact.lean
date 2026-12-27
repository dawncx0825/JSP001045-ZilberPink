import JSP1045.MarkFrobSpecial
import JSP1045.MarkFrobModel
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange

/-! Purity for the action on a smooth projective generic fiber.
The coefficient ring D is fixed by the chosen lift of geometric Frobenius. -/
noncomputable section
set_option maxHeartbeats 24000
namespace JSP1045.FrobWeight

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence Deep PeriodRelations CycleClass
  EffectivePlaces FinitePlaces.EtaleRealization

private lemma factor_cart {S T U : Scheme.{0}} {a : S ⟶ T} {b : T ⟶ U}
    {X : SFT S} {Z : SFT U} (c : SFT.Cart (a ≫ b) X Z) :
    ∃ d : SFT.Cart a X (Z.baseChange b), d.hom ≫ (Z.cart b).hom = c.hom := by
  let h := Z.cart b
  have e : c.hom ≫ Z.π = (X.π ≫ a) ≫ b := by rw [c.over,Category.assoc]
  let f := h.pb.lift c.hom (X.π ≫ a) e
  have ef : f ≫ h.hom = c.hom := h.pb.lift_fst ..
  have sq : IsPullback f X.π (Z.baseChange b).π a := by
    refine IsPullback.of_right ?_ (h.pb.lift_snd ..) h.pb
    rw [ef]
    exact c.pb
  exact ⟨⟨f,sq⟩,ef⟩


variable {p ℓ n : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {R D k L : Type} [CommRing R] [CommRing D] [Field k] [Field L]
    [CharP L p] [IsAlgClosed L]
    {w : R →+* L} [IsLocalHom w] {r : D →+* R} {τ : R →+* R}
    {σ : k →+* k} {j : R →+* k} {t : D →+* k}
    {X : SchFT D} {A : SchFT k}

theorem compact_pure [SmoothGeneric] [EtProperBaseChange.{0}]
    (hX : SP X) (hj : IsVal p j) (hl : ℓ ≠ p) (pur : (etaleQ L ℓ).PureFrob p)
    (e : ∀ y, j (τ y) = σ (j y)) (hn : 0 < n) (h : ∀ y, w (τ y) ^ (p^n) = w y)
    (ht : ∀ a, τ (r a) = r a) (ht' : j.comp r = t)
    (a : SFT.Cart (Sp.map t) A X) (hs : Sp.map σ ≫ Sp.map t = Sp.map t) (i : ℤ) :
    PureAction (p^n) i (Et.pullQ ℓ i (a.act (Sp.map σ) hs).hom) := by
  let Y := X.baseChange (Sp.map r)
  let c := X.cart (Sp.map r)
  let B := Y.baseChange (Sp.map w)
  let b := Y.cart (Sp.map w)
  have hc : Sp.map τ ≫ Sp.map r = Sp.map r := by
    rw [← Sp.map_comp,show τ.comp r = r from RingHom.ext ht]
  have hg : Sp.map σ ≫ Sp.map j = Sp.map j ≫ Sp.map τ := by
    rw [← Sp.map_comp,← Sp.map_comp,show j.comp τ = σ.comp j from RingHom.ext e]
  have ht'' : Sp.map t = Sp.map j ≫ Sp.map r := by rw [← Sp.map_comp,ht']
  obtain ⟨d,ed⟩ := factor_cart (a.cast ht'')
  rw [SFT.Cart.cast_hom] at ed
  have hc' : (a.act (Sp.map σ) hs).hom ≫ d.hom = d.hom ≫ (c.act (Sp.map τ) hc).hom := by
    apply c.pb.hom_ext
    · rw [Category.assoc,Category.assoc,c.act_hom,ed,a.act_hom]
    · rw [Category.assoc,Category.assoc,d.over,SFT.Cart.over,
        ← Category.assoc,← Category.assoc,SFT.Cart.over,d.over,Category.assoc,
        Category.assoc,hg]
  have : Smooth Y.π := MorphismProperty.of_isPullback (P := @Smooth) c.pb hX.1
  have : IsProjective Y.π := IsProjective.of_isPullback c.pb hX.2
  have := IsProjective.isProper Y.π
  have hB : SP B :=
    ⟨MorphismProperty.of_isPullback (P := @Smooth) b.pb inferInstance,
      IsProjective.of_isPullback b.pb inferInstance⟩
  obtain ⟨F,hF,hG⟩ := reduction_frobenius c b hc hn h ht
  intro _
  exact good_reduction hj hl d b hB pur hn hF _ _ _ hc' hG i

end JSP1045.FrobWeight
#print axioms JSP1045.FrobWeight.compact_pure
