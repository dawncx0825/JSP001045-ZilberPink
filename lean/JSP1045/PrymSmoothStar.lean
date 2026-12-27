import JSP1045.PrymShrink
import OAI.NumberTheory.Transcendence.Geo.Smooth.Basic

/-! Only a local calculation at each point above the central face is
needed to obtain a smooth punctured family with all the free parameters. -/
noncomputable section
namespace JSP1045.Prym.FreeBase
open AlgebraicGeometry CategoryTheory Filter Topology
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {S : AffineChart E} {α : Type} [Finite α] (B : FreeBase S α)

theorem smooth_star {X : Scheme.{0}} (π : X ⟶ Sp B.Y.A) [IsProper π]
    (near : ∀ x : X, B.t ∈ (π x).asIdeal →
      ∀ᶠ y in 𝓝 x, B.t ∉ (π y).asIdeal → π.SmoothAt y) :
    ∃ (C : FreeBase S α) (l : Hom C.Y.H B.Y.H), C.x = B.x.comp l ∧
      C.t = l.ψ B.t ∧ C.k = l.ψ ∘ B.k ∧
      (∀ c h i, C.branch c h i = l.ψ (B.branch c h i)) ∧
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
  obtain ⟨C,l,cx,ct,ck,b,h⟩ := B.shrink Z cl off
  refine ⟨C,l,cx,ct,ck,b,?_⟩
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

end JSP1045.Prym.FreeBase
#print axioms JSP1045.Prym.FreeBase.smooth_star
