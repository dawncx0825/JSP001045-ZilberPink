/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors), via JSP1045/SliceField.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/
  OAI/NumberTheory/Transcendence/Geo/Affine/Jouanolou.lean
  OAI/NumberTheory/Transcendence/Geo/Affine/WeakOfStrong.lean
Changes for JSP1045. A single projection works on all complex fibers,
without any connectedness assumption.
-/
import OAI.NumberTheory.Transcendence.Geo.Affine.Jouanolou
import OAI.NumberTheory.Transcendence.Geo.SA.Scheme
import OAI.NumberTheory.Transcendence.Geo.SA.Topology
import JSP1045.MarkCurve

noncomputable section
namespace JSP1045.PanelGrowth
open Function AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence
open SFT Cell PeriodBounds.GeometricFamilies

variable {R : Type} [CommRing R] [IsNoetherianRing R]

theorem affine_projection (X : SchFT R) [Smooth X.π] [IsQuasiProjective X.π] :
    ∃ (A : SchFT R) (p : A ⟶ X), Smooth A.π ∧ IsAffine A.X ∧
      ∀ q : (Sp R).pt ℂ, Injective (pullB q ℂ 1 (singleMap p)) := by
  obtain ⟨_,h⟩ := IsQuasiProjective.exists_isAmple X.π
  obtain ⟨Y,p₀,n,aff,-,hp⟩ := h.jouanolou
  have b₀ : p₀.LocallyAffineSpace := fun x => by
    obtain ⟨_,hx,e⟩ := hp x
    exact ⟨_,hx,n,e⟩
  have := b₀.smooth
  have : IsSFT (p₀ ≫ X.π) := {}
  let A : SchFT R := ⟨Y,p₀ ≫ X.π⟩
  let p : A ⟶ X := ⟨p₀,rfl⟩
  have hp' : Smooth p.hom := b₀.smooth
  refine ⟨A,p,p.smooth_π,aff,fun q => ?_⟩
  have soft : SoftMap (p.pt (s := q)) :=
    b₀.soft_pt.restrict (p := fun x => X.π.pt x = q)
      (q := fun y => (p₀ ≫ X.π).pt y = q)
      (fun y => by rw [Scheme.pt.pt_comp])
  have := Geo.SASpace.metrizable Set.univ (X.pt q)
  obtain ⟨σ,hσ⟩ := soft.section_exists
  have e : (p.an q).comp σ = .id _ := ContinuousMap.ext hσ
  have l : LeftInverse (Betti.pullH ℂ σ 1) (Betti.pullH ℂ (p.an q) 1) := by
    intro x
    rw [← LinearMap.comp_apply, ← Betti.pullH_comp,e,Betti.pullH_id]
    rfl
  intro x y hxy
  apply (singleB q ℂ 1 X).injective
  apply l.injective
  rw [← singleB_pullB,← singleB_pullB,hxy]

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.affine_projection
