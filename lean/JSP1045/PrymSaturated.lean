import JSP1045.PrymIdentify
import JSP1045.PrymDivNode

/-! A projective double cover smoothing with free interior parameters.
No smoothness assumption on the covers is required. -/
noncomputable section
namespace JSP1045.Prym.FreeBase
open AlgebraicGeometry CategoryTheory Filter Topology
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {S : AffineChart E} {α : Type} [Fintype α] (B : FreeBase S α)
    {X : Scheme.{0}} [IsLocallyNoetherian X] (π : X ⟶ Sp B.Y.A)
    [Smooth π] {L : X.Line} {s h : X.Raw} {w : α → X.Raw}

lemma near_family (b : Transverse π L s h) (hw : ∀ i, (L^2).Reg (w i))
    (D : DoubleCover L (B.family π s h w)) :
    ∀ x : D.Y, B.t ∈ ((D.p ≫ π) x).asIdeal →
      ∀ᶠ y in 𝓝 x, B.t ∉ ((D.p ≫ π) y).asIdeal → (D.p ≫ π).SmoothAt y := by
  apply B.puncture π D (B.two_unit π) b.sr b.hr (B.combine_reg π B.k hw)
    (fun x _ => b.simple x)
  intro x nt ns hu hf
  exact (D.universal.node (B.family_reg π b hw) nt ns hu (B.two_unit π _) hf).1

set_option maxHeartbeats 600000 in
theorem smoothing [IsProper π] (b : Transverse π L s h) (hw : ∀ i, (L^2).Reg (w i)) :
    ∃ (C : FreeBase S α) (l : Hom C.Y.H B.Y.H), C.x = B.x.comp l ∧
      C.t = l.ψ B.t ∧ C.k = l.ψ ∘ B.k ∧
      (∀ c h i, C.branch c h i = l.ψ (B.branch c h i)) ∧
      ∀ (Y : Scheme.{0}) (a : Y ⟶ X) (p : Y ⟶ Sp C.star.U.A),
        IsPullback a p π (Sp.map (C.star.loc.ψ.comp l.ψ)) →
        ∃ D : DoubleCover (a.lineMap L) (C.interior s h w a p),
          Smooth (D.p ≫ p) ∧ IsProper (D.p ≫ p) ∧
          IsFinite D.p ∧ Flat D.p ∧ Surjective D.p ∧ ∀ y, D.p.finrank y = 2 := by
  obtain ⟨D,_,_,_,_⟩ := B.family_cover π b hw
  obtain ⟨C,l,cx,ct,ck,cb,hsm⟩ := B.smooth_star (D.p ≫ π) (B.near_family π b hw D)
  refine ⟨C,l,cx,ct,ck,cb,?_⟩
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
#print axioms JSP1045.Prym.FreeBase.smoothing
