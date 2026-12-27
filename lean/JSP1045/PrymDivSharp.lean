import JSP1045.PrymDivConnected
import JSP1045.PrymDivSpan

/-! Vertical span of the actual marked smoothing, in arbitrary rational
coordinates and over every individual loop of the Legendre family. -/
noncomputable section
namespace JSP1045.Prym.MarkedSmoothing
open AlgebraicGeometry CategoryTheory Scheme SFT Filter
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Analytic

variable {K : Hall} {X : SNC K.A} {I : Type}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ} (Z : MarkedSmoothing X z N)


open OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection
open Betti Matrix

set_option maxHeartbeats 540000 in
theorem anti_span [Connectivity] [StiffGeometry] (hd : ∀ x, X.U.π.rdim x = 1)
    (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero)))) (x : Z.C.star.U.Pt)
    {n : Type} [DecidableEq n] [Fintype n]
    (d : (n → ℚ) ≃ₗ[ℚ] Z.cov.anti x) (A : Path x x → Matrix n n ℚ)
    (rep : ∀ q y, Z.cov.stiff.tr ℚ 1 (.mk q) (d y).val = (d (A q *ᵥ y)).val)
    (t : Path (Z.leg.pt x) (Z.leg.pt x)) :
    Submodule.span ℂ {M | ∃ q : Path x x, FixedBase Z.C.origin q ∧
      (q.map Z.leg.pt.continuous).Homotopic t ∧ (A q).map (algebraMap ℚ ℂ) = M} = ⊤ := by
  have := Z.bar_noetherian
  obtain ⟨u,v,i,hi,p⟩ := Z.pick hd pc x
  obtain ⟨D⟩ := Z.W.has_system
  exact Z.cov.matrix_span (x := x) (Z.slab x) D rfl u v hi (Z.bar_dim hd) p
    Z.leg Z.pull d A rep t

end JSP1045.Prym.MarkedSmoothing
#print axioms JSP1045.Prym.MarkedSmoothing.anti_span
