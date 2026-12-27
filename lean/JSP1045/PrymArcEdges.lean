import JSP1045.PrymArcTest
import JSP1045.PrymArcLocal

/-! An ordinary-section test at one marking implies the comparison on
every induction edge and every pair of marked rays. -/
noncomputable section
set_option maxHeartbeats 390000
namespace JSP1045.Prym.Bank
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart Filter _root_.Topology FlagGeneration.CurveDetection
open scoped Matrix.Norms.Elementwise
variable [Current] {S J : Hall} {b : CurveInduction S} {o : Hom J b.Y.H}
    {n m : Type} [DecidableEq n] [Fintype n] [Fintype m] [DecidableEq m]
    {V : Coeff (H b) n} {Y : Panel 2 J m}

def Single.sectionData {z : o.ψ b.t = 0} (a : Single (b := b) o z V Y) (gv : V.Good)
    (c : Continuous Y.P) {g : Pass J S} (r : b.x.comp o = g.toHom) :
    Section (b := b) o z V Y where
  dR := a.dR
  filt := a.filt
  img := a.img
  onto := a.onto
  weight := a.weight
  ar s t p := by
    obtain ⟨v⟩ := basic_exists o z (J.loc s)
    obtain ⟨w⟩ := basic_exists o z (J.loc t)
    exact ⟨basicArc r v,basicArc r w,of_anchor z r a.img gv.P_eq (cont_product c a.dR)
      Y.toArithmeticSystem a.u a.test s t _ _ p⟩

theorem Tests.edges {Y : Panel 2 S m} (h : Tests Y b V) (gv : V.Good) (c : Continuous Y.P) :
    Edges Y b V := by
  intro D U e f g a op face d unit one coord
  let r : Bank (D := D) (U := U) b e := ⟨f,g,a,op,face,d,unit,one,coord⟩
  have q : b.x.comp r.origin = g.toHom := by
    apply Hom.ext
    exact face.symm
  obtain ⟨t⟩ := h D g r.origin r.origin_zero q
  exact ⟨r.link (t.sectionData gv (c.comp g.lift.continuous) q) gv.P_eq⟩

end JSP1045.Prym.Bank
#print axioms JSP1045.Prym.Bank.Tests.edges
