import JSP1045.MarkGroupSpread
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree

/-! A complex point of a finite type scheme over a coefficient Hall admits
a smooth geometrically integral affine chart in its support closure.
The anchor is injective. The localization argument uses the smoothness
criterion as in OAI.NumberTheory.Transcendence.IteratedPeriods.MarkedSpreadExistence. -/
noncomputable section
namespace JSP1045.BettiFrame.Family

open AlgebraicGeometry CategoryTheory Set Function
open OAI.NumberTheory.Transcendence
open PeriodBounds.MarkedSystems PeriodBounds.ReturnBounds

private theorem to_hall {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {A S : Type} [CommRing A] [CommRing S] [Algebra E S] [Algebra.Smooth E S]
    (x : A →+* ℂ) (g : S →ₐ[E] ℂ) (f : A →+* S) (e : g.toRingHom.comp f = x)
    (hg : Injective g) (hi : IsImmersion (Sp.map f)) :
    ∃ (J : Hall) (f : A →+* J.A),
      IsImmersion (Sp.map f) ∧ Injective J.a.toRingHom ∧
      J.a.toRingHom.comp f = x := by
  have : IsDomain S := hg.isDomain g
  obtain ⟨L,_,_,fd,smooth,geom,_,scalar⟩ := Geometric.polish g
  let := Algebra.compHom S (algebraMap ℚ L)
  exact ⟨⟨L,S,geom,⟨g.toRingHom,scalar⟩⟩,f,hi,hg,e⟩

private theorem to_hall_away {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {A : Type} [CommRing A] [Algebra E A] (x : A →ₐ[E] ℂ)
    {B : Subalgebra E ℂ} (p : A →ₐ[E] B) (hp : Surjective p) (ep : ∀ z, B.val (p z) = x z)
    {d : B} (hd : d ≠ 0) (S : Type) [CommRing S] [Algebra B S] [Algebra E S]
    [IsScalarTower E B S] [IsLocalization.Away d S] [Algebra.Smooth E S] :
    ∃ (J : Hall) (f : A →+* J.A),
      IsImmersion (Sp.map f) ∧ Injective J.a.toRingHom ∧
      J.a.toRingHom.comp f = x.toRingHom := by
  have hu (y : Submonoid.powers d) : IsUnit (B.val y.val) := by
    obtain ⟨_,n,rfl⟩ := y
    exact ((map_ne_zero_iff B.val Subtype.val_injective).mpr (pow_ne_zero n hd)).isUnit
  let g : S →ₐ[E] ℂ := IsLocalization.liftAlgHom hu
  have ge (x : B) : g (algebraMap _ _ x) = B.val x := IsLocalization.lift_eq hu x
  have hg : Injective g := by
    apply (IsLocalization.lift_injective_iff hu).mpr
    intro x y
    refine ⟨fun e => ?_, fun e => congrArg _ (Subtype.val_injective e)⟩
    change B.val x = B.val y
    rw [← ge, ← ge, e]
  refine to_hall (E := E) (S := S) x.toRingHom g ((algebraMap B S).comp p.toRingHom)
    (RingHom.ext fun z => (ge (p z)).trans (ep z)) hg ?_
  have : IsClosedImmersion (Sp.map p.toRingHom) := IsClosedImmersion.spec_of_surjective _ hp
  have : IsOpenImmersion (Sp.map (algebraMap B S)) := IsOpenImmersion.of_isLocalization d
  rw [Sp.map_comp]
  infer_instance

private theorem smooth_local {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {A : Type} [CommRing A] [Algebra E A] [Algebra.FiniteType E A] (x : A →ₐ[E] ℂ) :
    ∃ (J : Hall) (f : A →+* J.A),
      IsImmersion (Sp.map f) ∧ Injective J.a.toRingHom ∧
      J.a.toRingHom.comp f = x.toRingHom := by
  let B := x.range
  let p : A →ₐ[E] B := x.rangeRestrict
  have hp : Surjective p := AlgHom.rangeRestrict_surjective _
  have : Algebra.FiniteType E B := Algebra.FiniteType.of_surjective p hp
  have : Algebra.FinitePresentation E B :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.IsSmoothAt E (⊥ : Ideal B) := by
    unfold Algebra.IsSmoothAt Localization.AtPrime
    rw [Ideal.primeCompl_bot]
    change Algebra.FormallySmooth E (FractionRing B)
    infer_instance
  obtain ⟨d,hd,sm⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth E (⊥ : Ideal B)
  change d ≠ 0 at hd
  let S := Localization.Away d
  exact to_hall_away x p hp (fun _ => rfl) hd S

variable {H : Hall}

/-- Retain the given point of the base, enlarging the constant number
field of the immersed chart when necessary. -/
theorem hall_point {X : Scheme.{0}} (π : X ⟶ Sp H.A) [LocallyOfFiniteType π]
    (x : X.pt ℂ) (hx : π.pt x = Sp.pt H.a.toRingHom) :
    ∃ (J : Hall) (f : PeriodBounds.MarkedSystems.Hom J H) (i : Sp J.A ⟶ X),
      IsImmersion i ∧ Injective J.a.toRingHom ∧ f.pt J.a = H.a ∧
      i ≫ π = Sp.map f.ψ ∧ i.pt (Sp.pt J.a.toRingHom) = x := by
  obtain ⟨R,_,j,_,hj⟩ : ∃ (R : Type) (_ : CommRing R) (j : Sp R ⟶ X)
      (_ : IsOpenImmersion j), x.support ∈ Set.range j :=
    ⟨_,_,X.affineCover.f (X.affineCover.idx x.support),
      inferInstanceAs (IsOpenImmersion (X.affineCover.f _)), X.affineCover.covers _⟩
  let p := Sp.pre (j ≫ π)
  have eq : Sp.map p = j ≫ π := Sp.map_pre _
  let := p.toAlgebra
  have : Algebra.FiniteType H.A R :=
    RingHom.finiteType_algebraMap.mp (show p.FiniteType from
      (show LocallyOfFiniteType (Sp.map p) ↔ _ from
        HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp (by rw [eq]; infer_instance))
  let := Algebra.compHom R (algebraMap H.E H.A)
  have : IsScalarTower H.E H.A R := .of_algebraMap_eq' rfl
  have : Algebra.FiniteType H.E R := Algebra.FiniteType.trans (S := H.A) inferInstance inferInstance
  let y := x.lift j hj
  have e : y.toRingHom.comp p = H.a.toRingHom := by
    apply Sp.ptEquiv.symm.injective
    change Sp.pt _ = Sp.pt _
    rw [← Sp.map_pt,eq,Scheme.pt.pt_comp,Scheme.pt.pt_lift,hx]
  let z : R →ₐ[H.E] ℂ := ⟨y.toRingHom,fun r =>
    (RingHom.congr_fun e (algebraMap H.E H.A r)).trans (H.a.commutes r)⟩
  obtain ⟨J,u,imm,inj,hu⟩ := smooth_local z
  let f := u.comp p
  have hf : J.a.toRingHom.comp f = H.a.toRingHom := by
    rw [show f = _ from rfl,← RingHom.comp_assoc,hu]
    exact e
  obtain ⟨le,comm⟩ := Geometric.includes J.geometric J.a.toRingHom J.a.commutes
    (f.comp (algebraMap H.E H.A)) (fun r => (RingHom.congr_fun hf _).trans (H.a.commutes r))
  refine ⟨J,⟨f,le,comm⟩,Sp.map u ≫ j,inferInstance,inj,Sol.ext (RingHom.congr_fun hf),?_,?_⟩
  · change _ = Sp.map (u.comp p)
    rw [Sp.map_comp,eq,Category.assoc]
  · rw [Scheme.pt.pt_comp,Sp.map_pt,Sp.toRingHom_pt,hu]
    change j.pt (Sp.pt y.toRingHom) = x
    rw [Sp.pt_toRingHom]
    exact Scheme.pt.pt_lift ..

end JSP1045.BettiFrame.Family
#print axioms JSP1045.BettiFrame.Family.hall_point
