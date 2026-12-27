import JSP1045.MarkFrobCriterion
import JSP1045.MarkFrobCycles
import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Purity.Frobenius

/-! The arithmetic weight condition for the marked variation of
a smooth projective pair, in any chart and after adjoining Tate. -/
noncomputable section
namespace JSP1045.FrobWeight
open AlgebraicGeometry CategoryTheory Matrix Module
open OAI.NumberTheory.Transcendence Groups Cell PeriodBounds GeometricFamilies MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Period Jacobi.PeriodGeneration
open JSP1045.BettiFrame JSP1045.BettiFrame.Family PanelGauge

attribute [local instance] scalars cycles fixed_points pencils
  orientation weak_lefschetz cohomology_finite excision

theorem dyadic_purity : DyadicPurity := by
  intro p _ hp
  exact PeriodRelations.EffectivePlaces.Purity.et_purity p hp.ne'

theorem geometric {H : Hall} (P : SNC H.A) : GeometricTest P :=
  geometric_dyadic dyadic_purity P

variable {L K J : Hall} {Q : SNC L.A} {n : ℕ}
    {z : Option (Fin 1) → (SFT.base (Sp L.A) ⟶ Q.U)}
    {m : Marking L (Fin n) (Q.U.markCell z) 1}
    {dR : Basis (Fin n) L.A ((Q.U.markCell z).HN 1)} {V : Panel 2 L (Fin n)}

theorem period_frame_frobenius (h : m.DefinesPeriodFrame dR V) : HasFrobenius V :=
  ((geometric Q).openTest.absolute (Option (Fin 1))).panel h

theorem weight (h : m.DefinesPeriodFrame dR V)
    {u : Pass K L} {C : GL (Fin n) ℚ} {D : GL (Fin n) K.A}
    {f : Pass J K} {i : FI}
    (b : Box (n := FI.of (Fin n)) i ((PanelGauge.panel (V.dual.pull u) C D).pull f)) :
    MumfordTate.WeightCondition b.X.plusTate :=
  ((geometric Q).openTest.absolute (Option (Fin 1))).chart h b

end JSP1045.FrobWeight
#print axioms JSP1045.FrobWeight.dyadic_purity
#print axioms JSP1045.FrobWeight.geometric
#print axioms JSP1045.FrobWeight.period_frame_frobenius
#print axioms JSP1045.FrobWeight.weight
