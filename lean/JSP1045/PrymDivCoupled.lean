import JSP1045.PrymDivRealize
import JSP1045.PrymPureFree

/-! Existence of a coupled variation with full monodromy from the
marked SNC curve, including the comparison with the actual period frame. -/
noncomputable section
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory SFT
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Coefficients FlagGeneration.CurveDetection

theorem rich_smoothing {K : Hall} {I : Type} [Finite I] (X : SNC K.A)
    (z : I → (base (Sp K.A) ⟶ X.U)) (inj : Function.Injective K.a.toRingHom)
    (hd : ∀ x, X.U.π.rdim x = 1)
    (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero)))) (N : ℕ) :
    ∃ (Z Y : MarkedSmoothing X z N) (k : ℕ) (V : Coeff Y.C.star.U.H (Fin k)),
      V.Good ∧ V.w = 1 ∧ MinusAction Y.C.star.U.H Y.cov.curve Y.cov.flip V.toArithmeticSystem ∧
      Z.Source Y V ∧ (Y.coupled V).Good ∧ (Y.coupled V).w = 0 ∧
      Rich (Y.coupled V).toArithmeticSystem := by
  let := Analytic.Connectivity.assemblyStep
  let : Betti.StiffGeometry := @Betti.StiffGeometry.assemblyStep
    Betti.AnalyticMoves.assemblyStep Betti.StiffTopology.assemblyStep
  obtain ⟨A⟩ := marked_smoothing X z inj hd N
  obtain ⟨Z,pp⟩ := A.pure_rechart
  exact ⟨Z,Z.realize_rich pp hd pc⟩

end JSP1045.Prym
#print axioms JSP1045.Prym.rich_smoothing
