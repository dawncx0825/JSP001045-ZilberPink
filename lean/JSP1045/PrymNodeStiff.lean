import JSP1045.PrymNodeLocal

/-! Stiffness over an actual marking space. -/
noncomputable section
set_option maxHeartbeats 160000
namespace JSP1045.Prym.NodeOrbit
open AlgebraicGeometry CategoryTheory Function Module SFT
open OAI.NumberTheory.Transcendence Groups Cell PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open HallTile BettiFrame BettiFrame.Family

theorem stiff_node (V : Hall) (Y : SNC V.A) {D : SchFT V.A} [Etale D.π] [IsProjective D.π]
    (u : D ⟶ Y.U) :
    (Cell.pair u).Stiff (anOver _) V.seat ∧ (single Y.U).Stiff (anOver _) V.seat := by
  let := MarkArtin.laws
  exact ⟨(BettiMarkingLaws.solid (node_compatible Y u)).comp V.seat,
    (BettiMarkingLaws.solid (Compatible.single Y)).comp V.seat⟩

end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.stiff_node
