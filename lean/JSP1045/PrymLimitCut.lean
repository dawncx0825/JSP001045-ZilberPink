import JSP1045.PrymChosenFrame

/-! Fix the geometric input of the arithmetic detector to a single marked
smoothing. The base changes here retain the prescribed vertical monodromy. -/
noncomputable section
namespace JSP1045.Prym
open Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Period Jacobi Coefficients FlagGeneration.CurveDetection
open HallTile
attribute [local instance] Tangent.Edge.current
variable {H S : Hall} {α : Type} [Fintype α] {n l : Type}
    [DecidableEq n] [Fintype n] [DecidableEq l] [Fintype l]

def LimitCut (B : FreeBase (hallChart S) α) (L : Coeff B.star.U.H n)
    (M : Panel 2 H l) (v : Pass S H) : Prop :=
  ∃ (T : Hall) (f : Pass T S) (C : FreeBase (hallChart T) α)
    (d : Hom C.Y.H B.Y.H) (a : Pass C.star.U.H B.star.U.H)
    (D : GL n C.star.U.A) (i j : FI) (Y : Panel 2 T i) (P : Panel 2 T j)
    (q : (M.pull (v.comp f)).Map P),
    DenseFinite f ∧ B.Cartesian f.toHom C d a ∧
    ShiftGE (L.pull a).grade (L.pull a).grade 0 D.val ∧
    Comparison Y C.toCurveInduction ((L.pull a).basisChange D) ∧
    Framed Y ∧ Extract Y P ∧ q.Mono

theorem LimitCut.generated {B : FreeBase (hallChart S) α} {L : Coeff B.star.U.H n}
    {M : Panel 2 H l} {v : Pass S H} (e : LimitCut B L M v)
    (dv : DenseFinite v) (g : L.Good) (wt : L.w = 0)
    (span : FullVerticalSpan (B.x.comp B.star.loc) L.toArithmeticSystem) :
    Generated M := by
  obtain ⟨T,f,C,d,a,D,i,j,Y,P,q,df,h,fil,cmp,fr,ext,mono⟩ := e
  exact from_limit h g wt span D fil cmp fr ext _ (dv.comp df) q mono

end JSP1045.Prym
#print axioms JSP1045.Prym.LimitCut.generated
