import JSP1045.PrymAntiSystem

/-! Coordinates of the anti-invariant summand along a marked path. -/
noncomputable section
set_option maxHeartbeats 120000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Matrix Function Module
open OAI.NumberTheory.Transcendence Cell PeriodBounds GeometricFamilies MarkedSystems

variable {H : Hall} {X : SchFT H.A} {j : X ⟶ X}
    {k : Type} [Fintype k] [DecidableEq k]
    {B : ArithmeticSystem 2 H k} (A : AntiMarking X j B)

theorem AntiMarking.marked_tr (h : (single X).Stiff (SFT.anOver _) H.seat)
    (x y : H.Mark) (p : Path x y) (v : k → ℚ) :
    h.tr ℚ 1 (.mk (p.map H.loc.continuous)) (A.coord x v).val = (A.coord y v).val := by
  have g := A.coord_tr h x y (p.map H.loc.continuous) v
  have e : (B.betti x y (.mk (p.map H.loc.continuous))).val *ᵥ v = v := by
    change (B.betti x y ((Path.Homotopic.Quotient.mk p).map H.loc)).val *ᵥ v = v
    rw [B.betti_loc,Units.val_one,one_mulVec]
  exact Eq.mp (congrArg (fun w => h.tr ℚ 1 (.mk (p.map H.loc.continuous))
    (A.coord x v).val = (A.coord y w).val) e) g

end JSP1045.Prym
#print axioms JSP1045.Prym.AntiMarking.marked_tr
