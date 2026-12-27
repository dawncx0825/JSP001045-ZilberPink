import JSP1045.PrymFullCut

/-! Apply the vertical span criterion directly after the graph test. -/
noncomputable section
set_option maxHeartbeats 570000
namespace JSP1045.Prym.LogChange
open Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Period Jacobi Coefficients FlagGeneration.CurveDetection
open HallTile MumfordTate.Spec Lattice.Chart Tangent Transport
attribute [local instance] Tangent.Edge.current
variable {S H : Hall} {α : Type} [Fintype α] {n l : Type}
    [DecidableEq n] [Fintype n] [DecidableEq l] [Fintype l]
    {B : FreeBase (hallChart S) α} {V : Coeff B.star.U.H n}
    {R : Model B.toCurveInduction V} (L : LogChange B V R)
    {j : Hom L.J B.Y.H} {W : Coeff B.star.U.H (Fin 2)}

theorem generate {M : Panel 2 H l} {v : Pass S H} (h : L.Focus j)
    (cf : L.FullyCompared j W)
    (clock : ∀ (D : Hall) (g : Pass D S) (o : Hom D B.Y.H)
      (z : o.ψ B.t = 0), B.x.comp o = g.toHom →
      Nonempty (Cusp.ClockRows B.toCurveInduction o z W))
    (build : L.OnFrames h W M v)
    (dv : DenseFinite v) (gv : V.Good) (gw : W.Good) (wt : (V.tensor W).plus.w = 0)
    (sp : FullVerticalSpan (L.C.x.comp L.C.star.loc) ((V.tensor W).plus.pull L.a).toArithmeticSystem) :
    Generated M := by
  have cut := L.cut (v := v) h cf clock build
  exact cut.generated (dv.comp (DenseFinite.principal L.op))
    ((gv.tensor gw).plus.pull L.a) wt sp

end JSP1045.Prym.LogChange
#print axioms JSP1045.Prym.LogChange.generate
