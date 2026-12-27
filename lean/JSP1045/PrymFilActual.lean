import JSP1045.PrymFilTate

/-! An actual framed panel on any étale refinement of the focus admits
a Tate arrow as soon as it admits an ordinary unit line. -/
noncomputable section
set_option maxHeartbeats 410000
namespace JSP1045.Prym.LogChange
open Matrix Function
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems IteratedPeriods MumfordTate.Spec
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric Transport Period
open Lattice.Chart FlagGeneration.CurveDetection Disk
variable [Current] {S T U : Hall} {α : Type} [Fintype α]
    {n m : Type} [DecidableEq n] [Fintype n] [Fintype m] [DecidableEq m]
    {B : FreeBase (hallChart S) α} {V : Coeff B.star.U.H n}
    {R : Model B.toCurveInduction V} (L : LogChange B V R)
    {j : Hom L.J B.Y.H} {W : Coeff B.star.U.H (Fin 2)}
    {M : Matrix (Fin 2) (Fin 2) ℂ} {E : GL (Fin 2) ℂ}
    {f : Pass T L.J} {A : T.Mark → Matrix m (n × Fin 2) ℂ}
    {G : Bank.Rows (b := B.toCurveInduction) (j.comp f.toHom) (R.pair W) A}

theorem frame_tate (F : G.Frame) (h : L.Focus j) (gv : V.Good)
    (Z : Cusp.ClockRows B.toCurveInduction (j.comp f.toHom) G.zero W)
    (nm : M^2 = 0)
    (hw : ∀ y : B.Y.Pt, y B.t = 0 → FaceLimit B.toCurveInduction y W.P M E)
    (rel : M * E.val = E.val * Cusp.N)
    (g : ∀ i, 0 ≤ V.grade i ∧ V.grade i ≤ 1) (a : W.grade 0 = 1) (b : W.grade 1 = 0)
    {s : T.Mark} (v : MarkedRay B.star.U.H
      (Bank.basicEdge B.toCurveInduction (j.comp f.toHom) G.zero) (T.loc s).toRingHom)
    (P : Matrix n n ℚ) (sq : P * P = 0)
    (p : (V.tr _ _ v.inertia).val = 1 + P.map (algebraMap ℚ ℚ_[2]))
    (q : Pass U T) (unit : HasUnit (m := FI.of m) (F.panel.pull q)) :
    ∃ (e : TensorExpr) (u : (Panel.tate 2 U 1).Map (pan (F.panel.pull q) e)), u.Mono := by
  have r : B.x.comp (j.comp f.toHom) = (L.u.comp f).toHom := by
    change (B.x.comp j).comp f.toHom = _
    rw [h.1]
    rfl
  refine TwoStep.tate R G r Z v F gv (L.row_bounds F h gv ⟨2,nm⟩ hw rel g a b)
    nm rel (fun t => hw _ ?_) (fun t => L.local_limit h gv (f.pt (T.loc t))) P sq p q unit
  change T.loc t ((j.comp f.toHom).ψ B.t) = 0
  rw [G.zero,map_zero]

end JSP1045.Prym.LogChange
#print axioms JSP1045.Prym.LogChange.frame_tate
