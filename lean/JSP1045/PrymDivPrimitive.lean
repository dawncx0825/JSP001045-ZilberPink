import JSP1045.PrymNodeEval
import OAI.NumberTheory.Transcendence.Geo.Betti.Path

/-! Local primitives for a prescribed singular cochain on an analytic fibre. -/
noncomputable section
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme Filter Topology Function
open OAI.NumberTheory.Transcendence LogFam LogSch Analytic Betti

def LocalPrimitive {S : Scheme.{0}} (X : SFT S) (b : S.pt ℂ)
    (c : (cochain ℂ (X.π.An b)).E 1) (m : (omega X).Raw) (x : X.π.An b) : Prop :=
  ∃ U ∈ 𝓝 x, ∃ f : X.π.An b → ℂ,
    (∀ {y z} (p : Path y z), (∀ t, p t ∈ U) → pathEval p c = f z - f y) ∧
    ∀ w : ℂ → X.π.An b, HolAt w 0 → w 0 ∈ U →
      HolAt (f ∘ w) 0 ∧ deriv (f ∘ w) 0 = analyticValue (X := X) (holVelocity w 0) m

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.LocalPrimitive
