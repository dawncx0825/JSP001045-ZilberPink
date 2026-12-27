import JSP1045.PrymPolyPool

/-! The base étale coordinates occur among the spatial coordinates
kept constant on the chosen radial disk. -/
noncomputable section
namespace JSP1045.Prym.FreeBase
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink AG Jacobi Transport Analytic
variable {H : Hall} {α : Type} [Finite α]

def FixedCoords (C : FreeBase (hallChart H) α) : Prop :=
  ∃ (κ : Type) (_ : Finite κ) (y : κ → H.A),
    Charted H.E y ∧ ∀ i, ∃ j, C.x.ψ (y i) = C.ξ j

end JSP1045.Prym.FreeBase
#print axioms JSP1045.Prym.FreeBase.FixedCoords
