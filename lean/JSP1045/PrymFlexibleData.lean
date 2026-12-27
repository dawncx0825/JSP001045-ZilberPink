import JSP1045.PrymFlexibleAvoid

/-! Keep the morphism of the full affine charts, its punctured
restriction and the exact collapsed section through every change of
denominator. The two ambient curves need not have the same markings. -/
noncomputable section
set_option maxHeartbeats 56000
namespace JSP1045.Prym.MarkedSmoothing
open AlgebraicGeometry CategoryTheory Function SFT
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi


variable {K H S J : Hall} {α β : Type} [Finite α] [Finite β]
    (A : FreeBase (hallChart S) β) (X : SchFT A.star.U.A) (σ : X ⟶ X)
    (B : FreeBase (hallChart H) α) (o : Hom K B.Y.H) (P : SchFT B.star.U.A) (τ : P ⟶ P)

def AffineTrace : Prop :=
  ∃ (w : Pass S K) (d : Hom A.Y.H B.Y.H) (v : Pass A.star.U.H B.star.U.H)
    (a : Cart (Sp.map v.ψ) X P), w.Principal ∧ w.Pointed ∧
    a.Comm a σ τ ∧ d.ψ B.t = A.t ∧ B.star.loc.comp v.toHom = d.comp A.star.loc ∧
    ∀ {L : Hall} (p : Hom L A.Y.H), p.ψ A.t = 0 →
      d.comp p = (o.comp w.toHom).comp (A.x.comp p)


end JSP1045.Prym.MarkedSmoothing
#print axioms JSP1045.Prym.MarkedSmoothing.AffineTrace
