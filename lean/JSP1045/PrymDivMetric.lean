import JSP1045.PrymDivHolFlag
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

variable {J : Hall} {k : ℕ}
    {Y : SchFT J.A} {l : Y ⟶ Y} {V : Coeff J (Fin k)}
    {A : Type} [CommRing A] {σ : J.A →+* A} {W : SchFT A}
    (b : Cart (Sp.map σ) W Y) {N : AntiMarking Y l V.toArithmeticSystem}
    (z : (single W).HN 1) (v : Fin k → A)

variable {b z v}

theorem Measured.flag [Extraction] [Geo.Comparison] [IsProjective W.π]
    (m : Measured b z v N) (h : FlagsAnti V N) (hz : FromGlobal z)
    (a : ℝ → J.Mark) (t : ℝ → A →+* ℂ)
    (along : ∀ᶠ ε in 𝓕, (t ε).comp σ = J.eval (a ε)) :
    ∀ᶠ ε in 𝓕, (V.P (a ε)).val *ᵥ (t ε ∘ v) ∈ V.flag (a ε) 1 := by
  filter_upwards [along] with ε e
  exact FlagsAnti.holomorphic b h hz _ _ e (b.liftMap b l) _ (m _ _ e _ (b.comm_liftMap b l))

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.Measured.flag
end
