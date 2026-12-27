import JSP1045.PrymFlexible
import JSP1045.PrymTowerStar

/-! Keep the radial universal property through the two restrictions
in the construction of the smooth punctured family. This refines the
constructions in PrymShrink, PrymSmoothStar and PrymSaturated. -/
noncomputable section
set_option maxHeartbeats 530000
namespace JSP1045.Prym.FreeBase
open AlgebraicGeometry CategoryTheory Filter Topology
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi

variable {H : Hall} {α : Type} [Fintype α] (B : FreeBase (hallChart H) α)
    (hB : B.Flexible)

include hB
theorem smooth_flex {X : Scheme.{0}} (π : X ⟶ Sp B.Y.A) [IsProper π]
    (near : ∀ x : X, B.t ∈ (π x).asIdeal →
      ∀ᶠ y in 𝓝 x, B.t ∉ (π y).asIdeal → π.SmoothAt y) :
    ∃ (C : FreeBase (hallChart H) α) (l : Hom C.Y.H B.Y.H), C.Flexible ∧ C.x = B.x.comp l ∧
      C.t = l.ψ B.t ∧ C.k = l.ψ ∘ B.k ∧
      ∀ (U : Scheme.{0}) (q : U ⟶ X) (f : U ⟶ Sp C.star.U.A),
        IsPullback q f π (Sp.map (C.star.loc.ψ.comp l.ψ)) → Smooth f := by
  let bad := {x : X | B.t ∉ (π x).asIdeal ∧ ¬ π.SmoothAt x}
  let Z : Set (PrimeSpectrum B.Y.A) := π '' closure bad
  have cl : IsClosed Z := π.isClosedMap _ isClosed_closure
  have off (p) (hp : p ∈ Z) : B.t ∉ p.asIdeal := by
    obtain ⟨x,hx,rfl⟩ := hp
    intro ht
    obtain ⟨y,hy,dy⟩ := mem_closure_iff_nhds.mp hx _ (near x ht)
    exact dy.2 (hy dy.1)
  obtain ⟨b,hb⟩ := isolate B.t Z cl off
  obtain ⟨C,l,hl,cx,ct,ck⟩ := B.restrict (1 - B.t*b) (by intro j hj; simp [hj])
  have h (p : PrimeSpectrum C.Y.A) : PrimeSpectrum.comap l.ψ p ∉ Z := by
    intro hp
    exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (hb _ hp) hl.unit)
  refine ⟨C,l,hB.inlet hl cx ct ck,cx,ct,ck,?_⟩
  intro U q f sq
  apply Scheme.Hom.smooth_iff_forall_smoothAt.mpr
  intro x
  apply Scheme.Hom.SmoothAt.baseChange sq
  have e : π (q x) = PrimeSpectrum.comap l.ψ
      (PrimeSpectrum.comap C.star.loc.ψ (f x)) :=
    congrArg (fun r : U ⟶ Sp B.Y.A => r x) sq.w
  by_contra ns
  apply h (PrimeSpectrum.comap C.star.loc.ψ (f x))
  refine ⟨q x,subset_closure ⟨?_,ns⟩,e⟩
  rw [e]
  change C.star.loc.ψ (l.ψ B.t) ∉ (f x).asIdeal
  rw [← ct]
  let := C.star.loc.ψ.toAlgebra
  have := C.star.inlet.away
  have u : IsUnit (C.star.loc.ψ C.t) := IsLocalization.Away.algebraMap_isUnit _
  exact fun v => (f x).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ v u)


variable {X : Scheme.{0}} [IsLocallyNoetherian X] (π : X ⟶ Sp B.Y.A)
    [Smooth π] {L : X.Line} {s h : X.Raw} {w : α → X.Raw}
theorem smoothing_flex [IsProper π] (b : Transverse π L s h) (hw : ∀ i, (L^2).Reg (w i)) :
    ∃ (C : FreeBase (hallChart H) α) (l : Hom C.Y.H B.Y.H), C.Flexible ∧ C.x = B.x.comp l ∧
      C.t = l.ψ B.t ∧ C.k = l.ψ ∘ B.k ∧
      ∀ (Y : Scheme.{0}) (a : Y ⟶ X) (p : Y ⟶ Sp C.star.U.A),
        IsPullback a p π (Sp.map (C.star.loc.ψ.comp l.ψ)) →
        ∃ D : DoubleCover (a.lineMap L) (C.interior s h w a p),
          Smooth (D.p ≫ p) ∧ IsProper (D.p ≫ p) ∧
          IsFinite D.p ∧ Flat D.p ∧ Surjective D.p ∧ ∀ y, D.p.finrank y = 2 := by
  obtain ⟨D,_,_,_,_⟩ := B.family_cover π b hw
  obtain ⟨C,l,cc,cx,ct,ck,hsm⟩ := B.smooth_flex hB (D.p ≫ π) (B.near_family π b hw D)
  refine ⟨C,l,cc,cx,ct,ck,?_⟩
  intro Y a p sq
  have hp : IsProper p := MorphismProperty.of_isPullback (P := @IsProper) sq inferInstance
  have e := B.interior_eq π s h w ct ck sq
  have hd : ((a.lineMap L)^2).Reg (C.interior s h w a p) := by
    rw [← e]
    simpa using (B.family_reg π b hw).pull a
  obtain ⟨F⟩ := doubleCover (b.ample.baseChange sq) hd
  obtain ⟨hf,hfl⟩ := F.universal.finite_flat hd
  exact ⟨F,smooth_transfer sq D hsm e F,inferInstance,hf,hfl,F.universal.surjective hd,
    F.universal.rank hd⟩

end JSP1045.Prym.FreeBase
#print axioms JSP1045.Prym.FreeBase.smoothing_flex
