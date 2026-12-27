import JSP1045.PrymPureGlue
import JSP1045.PrymPureFrame
import JSP1045.PrymPureSpread
import JSP1045.MarkArtin
import JSP1045.MarkRealization

/-! Construction of the H¹-panel and its integral anti-invariant
subpanel on the given punctured chart, assuming de Rham freeness. -/
noncomputable section
namespace JSP1045.Prym
open OAI.NumberTheory.Transcendence
open AlgebraicGeometry CategoryTheory Module Cell
open Geo PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients
open JSP1045.BettiFrame JSP1045.BettiFrame.Family

set_option maxHeartbeats 32000

variable {H : Hall} (Y : SchFT H.A) (j : Y ⟶ Y)
theorem pure_of_free [Smooth Y.π] [IsProjective Y.π] (h : Pure.FreePanels H Y j)
    {ι : Type} [Fintype ι] {t : ι → H.A}
    (et : Etched (H := H) t) (sq : j ≫ j = 𝟙 Y) : PurePanel H Y j := by
  let := inputMixed
  let := inputLog
  let := MarkArtin.laws
  let := MarkArtin.maps
  let := inputFrame
  have := h.1
  have := h.2
  let reg : Betti.AnRegular :=
    @Betti.AnRegular.assemblyStep
      (@Geo.SATopology.assemblyStep (@Effective.DNF.assemblyStepQE (@Effective.EffQE.assemblyStep)))
  obtain ⟨n,m,b,R,l,fr,i,hb,snd⟩ := free_compact (H := H) (ι := ι) (t := t) Y et
  exact pure_of_frame (H := H) Y j sq n m b R l fr i hb snd

#print axioms JSP1045.Prym.pure_of_free

end JSP1045.Prym
