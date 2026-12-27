import JSP1045.PrymComparisonCut

/-! A graph into the full cokernel times the original system
suffices. Allow shrinking after the comparison frame has been chosen. -/
noncomputable section
set_option maxHeartbeats 450000
namespace JSP1045.Prym
open Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Period Jacobi Coefficients FlagGeneration.CurveDetection
open Tangent HallTile
attribute [local instance] Tangent.Edge.current
variable {S T U H : Hall} {α : Type} [Fintype α]
    {B : FreeBase (hallChart S) α} {C : FreeBase (hallChart T) α}
    {f : Pass T S} {d : Hom C.Y.H B.Y.H} {a : Pass C.star.U.H B.star.U.H}
    {v : Pass S H}
    {n l r : Type} [DecidableEq n] [Fintype n] [DecidableEq l] [Fintype l]
    [DecidableEq r] [Fintype r] {X : Coeff B.star.U.H n} {M : Panel 2 H l}
    {Y : Panel 2 T r} {D : GL n C.star.U.A}

structure Diagram (Y : Panel 2 T r) (P : Panel 2 T l) : Prop where
  unit : HasUnit (m := FI.of r) Y
  graph : ∃ (k : FI) (Q : Panel 2 T k) (p : Q.Map Y) (q : Q.Map P), p.Mono ∧ q.Epi
  tate : ∃ (e : TensorExpr) (u : (Panel.tate _ _ 1).Map (pan (n := FI.of r) Y e)), u.Mono

def DirectDiagram (Y : Panel 2 T r) (M : Panel 2 H l) (v : Pass T H) : Prop :=
  ∃ (U : Hall) (g : Pass U T), DenseFinite g ∧ g.ψ.Etale ∧
    Diagram (Y.pull g) (M.pull (v.comp g))

theorem Comparison.direct_limit
    (cmp : Comparison Y C.toCurveInduction ((X.pull a).basisChange D))
    (ca : B.Cartesian f.toHom C d a) (df : DenseFinite f)
    (filter : ShiftGE X.grade X.grade 0 D.val)
    (snd : Y.Sound) (gr : Moderate Y.P) (diag : DirectDiagram Y M (v.comp f)) :
    LimitCut B X M v := by
  obtain ⟨U,g,dg,et,u,⟨k,Q,p,q,inj,sur⟩,⟨e,w,one⟩⟩ := diag
  exact cmp.limit_of_maps (m := FI.of r) (k := FI.of l) (b := k) (e := .x) (t := e)
    ca df filter dg et (Panel.Map.id _) Panel.Map.epi_id snd gr u
    p q inj sur w one (Panel.Map.id _) Panel.Map.mono_id

end JSP1045.Prym
#print axioms JSP1045.Prym.Comparison.direct_limit
