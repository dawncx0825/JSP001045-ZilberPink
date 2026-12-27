import JSP1045.PrymPureSpread
import JSP1045.PrymPurePanel
import JSP1045.PrymDivAvoid

/-! Joint choice of integral Betti coordinates and algebraic de Rham
frames after refining an actual marked smoothing. -/
noncomputable section
namespace JSP1045.Prym.MarkedSmoothing
open AlgebraicGeometry CategoryTheory SFT
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems
open JSP1045.Prym.Pure JSP1045.BettiFrame

variable {K : Hall} {X : SNC K.A} {I : Type}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ} (Z : MarkedSmoothing X z N)

include Z in
theorem free_both : ∃ Y : MarkedSmoothing X z N, FreePanels Y.C.star.U.H Y.cov.curve Y.cov.flip := by
  let := inputMixed
  let := inputLog
  have : Smooth Z.cov.curve.π := Z.cov.smooth
  have := Z.cov.proj_curve
  obtain ⟨r,hr,k⟩ := spread_family (H := Z.C.star.U.H) Z.cov.curve Z.cov.flip Z.cov.flip_sq
  obtain ⟨Y,f,j,w,_,co⟩ := Z.avoid r hr
  exact ⟨Y,k (K := Y.C.star.U.H) f w (Z := Y.cov.curve) Y.cov.flip Y.cov.flip_sq j co⟩

include Z in
theorem pure_rechart : ∃ Y : MarkedSmoothing X z N, PurePanel Y.C.star.U.H Y.cov.curve Y.cov.flip := by
  obtain ⟨Y,h⟩ := Z.free_both
  exact ⟨Y,Y.cov.pure_panel h⟩

end JSP1045.Prym.MarkedSmoothing
#print axioms JSP1045.Prym.MarkedSmoothing.pure_rechart
