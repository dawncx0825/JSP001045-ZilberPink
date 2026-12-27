import JSP1045.PrymDivCrossSheet
import JSP1045.PrymDivPotentials
/-! The overlap function on the original family restricts to the
difference of the normalized potentials at time zero. -/
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 200000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme Function SFT Set TopologicalSpace
open OAI.NumberTheory.Transcendence
variable {S : Scheme.{0}} {A : SFT S} {Y : Scheme.{0}} {K : Type} [Field K]
    {P : SNC K} {σ : Sp K ⟶ S}
    (a : Cart σ P.bar A) (d : Y ⟶ A.X) (w : (Sp K).pt ℂ)
    {s : A.X.Raw} {y : Y.Raw}
    {V : TopologicalSpace.Opens P.bar.X} {b : CechPair P (leftOpen P) V}
    {l r : P.bar.pt w → ℂ}
    (dat : ExactData P b w l r)
    {U₀ V₀ : Set (Y.pt ℂ)}
    (unit : ∀ x ∈ (leftOpen P ⊓ V : TopologicalSpace.Opens P.bar.X), IsUnit (a.hom.rawMap s x))
    (view : ∀ (z : Y.pt ℂ) (u : P.bar.pt w), d.pt z = a.hom.pt u.val →
      (z ∈ U₀ ↔ u.val.support ∈ leftOpen P) ∧ (z ∈ V₀ ↔ u.val.support ∈ V))

include dat unit view in
theorem signed_jump (x : Y.pt ℂ) (u : P.bar.pt w)
    (e : d.pt x = a.hom.pt u.val) {ζ : ℂ} (h : x.eval y = ζ * (d.pt x).eval s)
    (hx : x ∈ U₀ ∩ V₀) :
    crossingValue a d w s y b.f x = ζ * (l u - r u) := by
  have m : u.val.support ∈ (leftOpen P ⊓ V : TopologicalSpace.Opens P.bar.X) :=
    ⟨(view x u e).1.mp hx.1,(view x u e).2.mp hx.2⟩
  rw [crossing_sheet a d w _ _ _ e (unit _ m) h,dat.jump u m]
  ring

include dat unit view in
theorem both_jumps {W : Type} [TopologicalSpace W] (f : P.bar.pt w ≃ₜ W)
    (pos neg : W → Y.pt ℂ)
    (base : ∀ x, d.pt (pos (f x)) = a.hom.pt x.val ∧ d.pt (neg (f x)) = a.hom.pt x.val)
    (sign : ∀ z, (pos z).eval y = (d.pt (pos z)).eval s ∧
      (neg z).eval y = -(d.pt (neg z)).eval s) :
    (∀ z, pos z ∈ U₀ ∩ V₀ → crossingValue a d w s y b.f (pos z) =
      (l ∘ f.symm) z - (r ∘ f.symm) z) ∧
    ∀ z, neg z ∈ U₀ ∩ V₀ → crossingValue a d w s y b.f (neg z) =
      (r ∘ f.symm) z - (l ∘ f.symm) z := by
  constructor
  · intro z hz
    obtain ⟨u,rfl⟩ := f.surjective z
    have eq := signed_jump a d w dat unit view _ u (base u).1 (y := y) (ζ := 1)
      (by rw [one_mul];exact (sign _).1) hz
    simpa only [one_mul,comp_apply,Homeomorph.symm_apply_apply] using eq
  · intro z hz
    obtain ⟨u,rfl⟩ := f.surjective z
    have eq := signed_jump a d w dat unit view _ u (base u).2 (y := y) (ζ := -1)
      (by rw [neg_one_mul];exact (sign _).2) hz
    simpa only [neg_one_mul,neg_sub,comp_apply,Homeomorph.symm_apply_apply] using eq

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.both_jumps



