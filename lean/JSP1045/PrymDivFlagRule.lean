import JSP1045.PrymDivTable
import JSP1045.PrymDivReadOpen
import JSP1045.PrymFilAxisTests
set_option linter.unusedSectionVars false
/-! The anti-invariant Hodge flag along the measuring ray. -/
noncomputable section
set_option maxHeartbeats 110000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Matrix Function Module SFT Filter _root_.Topology
open OAI.NumberTheory.Transcendence Betti Cell PeriodBounds GeometricFamilies MarkedSystems Geo
open OAI.AlgebraicGeometry.ZilberPink Coefficients
open Near.Vary

local notation "𝓕" => 𝓝[>] (0:ℝ)

def FlagRule : Prop :=
  ∀ {J : Hall} {k : ℕ}
    {Y : SchFT J.A} {l : Y ⟶ Y} {V : Coeff J (Fin k)}
    {A : Type} [CommRing A] {σ : J.A →+* A} {W : SchFT A} [IsProjective W.π]
    {b : Cart (Sp.map σ) W Y} {N : AntiMarking Y l V.toArithmeticSystem}
    {z : (single W).HN 1} {v : Fin k → A},
    Measured b z v N → FlagsAnti V N → FromGlobal z →
    ∀ (a : ℝ → J.Mark) (t : ℝ → A →+* ℂ),
      (∀ᶠ ε : ℝ in 𝓕, (t ε).comp σ = J.eval (a ε)) →
      ∀ᶠ ε : ℝ in 𝓕, (V.P (a ε)).val *ᵥ (t ε ∘ v) ∈ V.flag (a ε) 1

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.FlagRule
end
