import JSP1045.PrymFocusComplete
import JSP1045.PrymDirectDiagram

/-! An arithmetic character on the base can be carried by the first
factor. The lattice, central section and geometric span stay fixed. -/
noncomputable section
set_option maxHeartbeats 470000
namespace JSP1045.Prym
open Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Period Jacobi Coefficients FlagGeneration.CurveDetection
open HallTile MumfordTate.Spec Lattice.Chart Tangent Transport
attribute [local instance] Tangent.Edge.current
variable {S : Hall} {α : Type} [Fintype α] {n : Type} [DecidableEq n] [Fintype n]
    {B : FreeBase (hallChart S) α} {V : Coeff B.star.U.H n}
    {R : Model B.toCurveInduction V} (L : LogChange B V R)

def Factor.first (C : Factor S) (B : FreeBase (hallChart S) α) (V : Coeff B.star.U.H n) :=
  (C.pull (B.x.comp B.star.loc)).coeff V

theorem Factor.good_first (C : Factor S) (B : FreeBase (hallChart S) α) {V : Coeff B.star.U.H n}
    (gv : V.Good) : (C.first B V).Good := Factor.good _ gv

def Factor.model (C : Factor S) (B : FreeBase (hallChart S) α) {V : Coeff B.star.U.H n}
    (R : Model B.toCurveInduction V) : Model B.toCurveInduction (C.first B V) :=
  ⟨R.σ,R.zero,R.kernel,R.k,R.U,R.clear,R.L⟩

def LogChange.twist (C : Factor S) : LogChange B (C.first B V) (C.model B R) :=
  ⟨L.J,L.u,L.C,L.d,L.a,L.op,L.pt,L.change,L.slide,L.eq,L.unit⟩

theorem LogChange.twist_focus (C : Factor S) {j : Hom L.J B.Y.H} (h : L.Focus j) :
    (L.twist C).Focus j := h

end JSP1045.Prym
#print axioms JSP1045.Prym.LogChange.twist_focus
