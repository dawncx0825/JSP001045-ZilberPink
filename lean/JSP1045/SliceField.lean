/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/
  OAI/NumberTheory/Transcendence/MixedTate/Nori/CurveSliceStep.lean
  OAI/NumberTheory/Transcendence/PeriodRelations/Proper/Curve/Marking.lean
  OAI/NumberTheory/Transcendence/Geo/Affine/Jouanolou.lean
  OAI/NumberTheory/Transcendence/Geo/Affine/WeakOfStrong.lean
Changes for JSP1045. Lift rational markings along the Jouanolou
projection, and slice over the field of definition of the input.
-/
import JSP1045.MarkCurve
import OAI.NumberTheory.Transcendence.Geo.Affine.Jouanolou
import OAI.NumberTheory.Transcendence.Geo.SA.Scheme
import OAI.NumberTheory.Transcendence.Geo.SA.Topology

noncomputable section
namespace JSP1045.BettiFrame
open Function AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open SFT Cell PeriodBounds.GeometricFamilies

namespace SliceField
variable {K : Type} [Field K] {A X : SchFT K}

open Scheme in
private lemma liftRaw {Y Z : Scheme.{0}} (p : Y ⟶ Z) (h : p.LocallyAffineSpace)
    (x : Sp K ⟶ Z) : ∃ a, a ≫ p = x := by
  obtain ⟨U,hU,n,e,eq⟩ := h (x (IsLocalRing.closedPoint K))
  have hr : Set.range x ⊆ Set.range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨t,rfl⟩
    rwa [Subsingleton.elim t (IsLocalRing.closedPoint K)]
  let r := IsOpenImmersion.lift U.ι x hr
  let f := AffineSpace.homOfVector r (fun _ : Fin n => 0)
  refine ⟨f ≫ e.inv ≫ (p ⁻¹ᵁ U).ι, ?_⟩
  rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, ← eq, Category.assoc e.hom, Iso.inv_hom_id_assoc,
    ← Category.assoc, show f ≫ _ = r from AffineSpace.homOfVector_over _ (fun _ : Fin n => 0), IsOpenImmersion.lift_fac]

private lemma lift_marker (p : A ⟶ X) (b : p.hom.LocallyAffineSpace)
    (x : base (Sp K) ⟶ X) : ∃ a, a ≫ p = x := by
  obtain ⟨a,ha⟩ := liftRaw p.hom b x.hom
  exact ⟨⟨a,by rw [← p.over, ← Category.assoc, ha, x.over]⟩, SFT.Hom.ext ha⟩

variable {q : (Sp K).pt ℂ}
private lemma inj_pullB (p : A ⟶ X)
    (h : Injective (Betti.pullH ℚ (p.an q) 1)) :
    Injective (pullB q ℚ 1 (singleMap p)) := by
  intro x y e
  apply (singleB q ℚ 1 X).injective
  apply h
  rw [← singleB_pullB, ← singleB_pullB, e]

variable [CharZero K]

theorem curveSlice (slice : WeakLefschetz.Slice) (σK : K →+* ℂ)
    (X : SchFT K) [IsQuasiProjective X.π] [Smooth X.π] [PathConnectedSpace (X.pt (Sp.pt σK))]
    {I : Type} [Finite I] (d : I → (base (Sp K) ⟶ X)) :
    ∃ (U : SchFT K) (u : I → (base (Sp K) ⟶ U)) (f : U ⟶ X),
      Smooth U.π ∧ (∀ y, U.π.rdim y = 1) ∧ PathConnectedSpace (U.pt (Sp.pt σK)) ∧
      IsAffine U.X ∧ Injective u ∧ (∀ i, u i ≫ f = d i) ∧
      Injective (pullB (Sp.pt σK) ℚ 1 (singleMap f)) := by
    obtain ⟨_,h⟩ := IsQuasiProjective.exists_isAmple X.π
    obtain ⟨Y,p₀,n,aff,-,hp⟩ := h.jouanolou
    have b₀ : p₀.LocallyAffineSpace := fun x => by
      obtain ⟨_,hx,e⟩ := hp x
      exact ⟨_,hx,n,e⟩
    have := b₀.smooth
    have : IsSFT (p₀ ≫ X.π) := {}
    let A : SchFT K := ⟨Y,p₀ ≫ X.π⟩
    let p : A ⟶ X := ⟨p₀,rfl⟩
    have hp' : Smooth p.hom := b₀.smooth
    have hA : IsAffine A.X := aff
    have soft : SoftMap (p.pt (s := Sp.pt σK)) :=
      b₀.soft_pt.restrict (p := fun x => X.π.pt x = Sp.pt σK)
        (q := fun y => (p₀ ≫ X.π).pt y = Sp.pt σK)
        (fun y => by rw [Scheme.pt.pt_comp])
    have := Geo.SASpace.metrizable Set.univ (X.pt (Sp.pt σK))
    obtain ⟨σ,hσ⟩ := soft.section_exists
    have : PathConnectedSpace (A.pt (Sp.pt σK)) := soft.pathConnectedSpace
    have := p.smooth_π
    choose a ha using fun i => lift_marker p b₀ (d i)
    obtain ⟨b,binj,hb⟩ := markAffine a
    let L := A.prod (A1 K)
    have : IsAffine L.X := prod_isAffine ..
    have : PathConnectedSpace (L.pt (Sp.pt σK)) :=
      let e := ((prodPtHomeo A _ (Sp.pt σK)).trans ((Homeomorph.refl _).prodCongr
        (A1.anHomeomorph (Sp.pt σK)))).symm
      e.surjective.pathConnectedSpace e.continuous
    have : PreconnectedSpace L.X := (L.π.denseRange_anSupport (Sp.pt σK)).preconnectedSpace
      (L.π.anSupport (Sp.pt σK)).continuous
    have : Nonempty L.X := (L.π.denseRange_anSupport (Sp.pt σK)).nonempty_iff.mp inferInstance
    let z : L.X := Classical.ofNonempty
    let m := L.π.rdim z
    have hm : 1 ≤ m := by
      dsimp only [m, L]; rw [rdim_prod, A1.rdim_π]; omega
    obtain ⟨U,f,u,_,hu,sU,dU,aU,cU,iU⟩ := slice σK L m
      (fun x => L.π.isLocallyConstant_rdim.apply_eq_of_preconnectedSpace x z) b 1 one_pos hm
    refine ⟨U,u,f ≫ fst A (A1 K) ≫ p, sU,dU,cU, aU, ?_, ?_, ?_⟩
    · intro i j e; apply binj; rw [← hu, ← hu, e]
    · intro i
      rw [← Category.assoc, hu, ← Category.assoc, hb, ha]
    · rw [pullB, singleMap_comp, pullS_comp, singleMap_comp, pullS_comp]
      refine (inj_pullB f (iU 1 (by norm_num))).comp
        ((bijective_pullB_affine _ _ _ _).1.comp (inj_pullB p ?_))
      have e : (p.an (Sp.pt σK)).comp σ = .id _ := ContinuousMap.ext hσ
      suffices h : LeftInverse (Betti.pullH ℚ σ 1) (Betti.pullH ℚ (p.an (Sp.pt σK)) 1) from h.injective
      intro x
      rw [← LinearMap.comp_apply, ← Betti.pullH_comp, e, Betti.pullH_id]
      rfl

end SliceField
end JSP1045.BettiFrame
#print axioms JSP1045.BettiFrame.SliceField.curveSlice
