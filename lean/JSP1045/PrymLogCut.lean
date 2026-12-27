import JSP1045.PrymTensorFrame
import JSP1045.PrymLimitCut

/-! The remaining limit comparison can use the explicit period matrix of
the logarithmic lattice, tensored with the unaltered Legendre period. -/
noncomputable section
set_option maxHeartbeats 240000
namespace JSP1045.Prym.LogChange
open Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Period Jacobi Coefficients FlagGeneration.CurveDetection
open HallTile MumfordTate.Spec Lattice.Chart
open scoped Kronecker
attribute [local instance] Tangent.Edge.current
variable {H S : Hall} {α : Type} [Fintype α] {n l : Type}
    [DecidableEq n] [Fintype n] [DecidableEq l] [Fintype l]
    {B : FreeBase (hallChart S) α} {V : Coeff B.star.U.H n}
    {R : Model B.toCurveInduction V} (L : LogChange B V R)
    (W : Coeff B.star.U.H (Fin 2))

def Cut (M : Panel 2 H l) (v : Pass S H) : Prop :=
  ∃ (T : Hall) (f : Pass T L.J) (C : FreeBase (hallChart T) α)
    (d : Hom C.Y.H L.C.Y.H) (a : Pass C.star.U.H L.C.star.U.H)
    (i j : FI) (Y : Panel 2 T i) (P : Panel 2 T j)
    (q : (M.pull ((v.comp L.u).comp f)).Map P),
    DenseFinite f ∧ L.C.Cartesian f.toHom C d a ∧
    Framed Y ∧ Extract Y P ∧ q.Mono ∧
    ∀ D : GL (n × Fin 2) C.star.U.A,
      ShiftGE (V.tensor W).plus.grade (V.tensor W).plus.grade 0 D.val →
      (∀ x, (((((V.tensor W).plus.pull L.a).pull a).basisChange D).P x).val =
        tatePeriod⁻¹ • (R.period (L.a.lift (a.lift x)) ⊗ₖ (W.P (L.a.lift (a.lift x))).val)) →
      Comparison Y C.toCurveInduction ((((V.tensor W).plus.pull L.a).pull a).basisChange D)

variable {L W} {M : Panel 2 H l} {v : Pass S H}

theorem Cut.limit (h : L.Cut W M v) :
    LimitCut L.C ((V.tensor W).plus.pull L.a) M (v.comp L.u) := by
  obtain ⟨T,f,C,d,a,i,j,Y,P,q,df,ca,fr,ex,m,c⟩ := h
  obtain ⟨D,fil,w⟩ := L.tensor_frame W a
  exact ⟨T,f,C,d,a,D,i,j,Y,P,q,df,ca,fil,c D fil w,fr,ex,m⟩

end JSP1045.Prym.LogChange
#print axioms JSP1045.Prym.LogChange.Cut.limit
