import JSP1045.MarkFrobAbsolute
import JSP1045.MarkRealization
import JSP1045.MarkArtin
import JSP1045.MarkBox

/-! The arithmetic weight test at the box of a marked family.
This is the input used by the boundary extraction criterion. -/
noncomputable section
namespace JSP1045.FrobWeight

open AlgebraicGeometry CategoryTheory Matrix Module
open OAI.NumberTheory.Transcendence Groups Cell PeriodBounds GeometricFamilies MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Period Jacobi.PeriodGeneration
open JSP1045.BettiFrame JSP1045.BettiFrame.Family PanelGauge

variable {L K J : Hall} {Q : SNC L.A} {n : ℕ}
    {z : Option (Fin 1) → (SFT.base (Sp L.A) ⟶ Q.U)}
    {m : Marking L (Fin n) (Q.U.markCell z) 1}
    {dR : Basis (Fin n) L.A ((Q.U.markCell z).HN 1)} {V : Panel 2 L (Fin n)}

theorem AbsoluteTest.panel (test : AbsoluteTest Q (SFT.markObj (Sp L.A) (Option (Fin 1))))
    (h : m.DefinesPeriodFrame dR V) : HasFrobenius V := by
  let :=  inputMixed
  let :=  MarkArtin.laws
  let :=  MarkArtin.maps
  have : IsProjective (SFT.markObj (Sp L.A) (Option (Fin 1))).π := marks_projective _
  exact test.marked (j := SFT.markMap z) (b := m) h.toDefinesRail

theorem AbsoluteTest.chart (test : AbsoluteTest Q (SFT.markObj (Sp L.A) (Option (Fin 1))))
    (h : m.DefinesPeriodFrame dR V)
    {u : Pass K L} {C : GL (Fin n) ℚ} {D : GL (Fin n) K.A}
    {f : Pass J K} {i : FI}
    (b : Box (n := FI.of (Fin n)) i ((PanelGauge.panel (V.dual.pull u) C D).pull f)) :
    MumfordTate.WeightCondition b.X.plusTate :=
  HasFrobenius.weight (((((test.panel h).dual.pull u).move C D).pull f).plus)

end JSP1045.FrobWeight
#print axioms JSP1045.FrobWeight.AbsoluteTest.chart
