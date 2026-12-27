import JSP1045.PrymGenerated
import JSP1045.PrymDivVertical
import JSP1045.PrymDivCoupled
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.BasisChange

/-! Keep the arithmetic span along the vertical direction while
changing the frame to extend across the central divisor. -/
noncomputable section
namespace JSP1045.Prym
open Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Period Jacobi Coefficients FlagGeneration.CurveDetection
open HallTile
attribute [local instance] Tangent.Edge.current

variable {H S T : Hall} {α : Type} [Fintype α]
    {B : FreeBase (hallChart S) α} {C : FreeBase (hallChart T) α}
    {f : Hom T S} {d : Hom C.Y.H B.Y.H} {a : Pass C.star.U.H B.star.U.H}
    {n l : Type} [DecidableEq n] [Fintype n] [DecidableEq l] [Fintype l]
    {L : Coeff B.star.U.H n} {M : Panel 2 H l}
    {i j : FI} {Y : Panel 2 T i} {P : Panel 2 T j}

theorem from_limit (h : B.Cartesian f C d a) (g : L.Good) (wt : L.w = 0)
    (span : FullVerticalSpan (B.x.comp B.star.loc) L.toArithmeticSystem)
    (D : GL n C.star.U.A) (filter : ShiftGE (L.pull a).grade (L.pull a).grade 0 D.val)
    (cmp : Comparison Y C.toCurveInduction ((L.pull a).basisChange D))
    (fr : Framed Y) (ext : Extract Y P)
    (u : Pass T H) (du : DenseFinite u) (q : (M.pull u).Map P) (mono : q.Mono) :
    Generated M := by
  refine ⟨T,u,j,P,q,du,mono,i,Y,fun hi => ?_,ext⟩
  apply cmp.native _ _ _ hi fr
  · exact Coeff.Good.basisChange (V := L.pull a) (M := D) (g.pull a) filter
  · rw [Coeff.basisChange_w,Coeff.pull_w,wt]
  · rw [Coeff.basisChange_toArithmeticSystem,Coeff.pull_toArithmeticSystem]
    exact h.rich span

end JSP1045.Prym
#print axioms JSP1045.Prym.from_limit
