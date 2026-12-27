import JSP1045.PrymGraphWeak
import JSP1045.PrymGraphDiagram
import JSP1045.PrymGraphTwist
import JSP1045.PrymFullCut

/-! Two geometric comparisons remain after fixing the ambient graph
and the arithmetic character. -/
noncomputable section
set_option maxHeartbeats 420000
namespace JSP1045.Prym.LogChange
open Matrix Function OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Period Jacobi Coefficients FlagGeneration.CurveDetection
open HallTile MumfordTate.Spec Lattice.Chart Tangent Transport Graph Near
attribute [local instance] Tangent.Edge.current
variable {S H : Hall} {α : Type} [Fintype α] {n l k : Type}
    [DecidableEq n] [Fintype n] [DecidableEq l] [Fintype l] [DecidableEq k] [Fintype k]
    {B : FreeBase (hallChart S) α} {V : Coeff B.star.U.H n}
    {R : Model B.toCurveInduction V} (L : LogChange B V R)
    {j : Hom L.J B.Y.H} (h : L.Focus j) (W : Coeff B.star.U.H (Fin 2))
    (M : Panel 2 H l) (v : Pass S H)
    (a : MarkedRay B.star.U.H (Bank.basicEdge B.toCurveInduction j h.2.1)
      (L.J.loc L.J.zero).toRingHom)
    (E : (n → ℚ) → (l → ℚ) → Prop) (i : Matrix n k ℚ) (p : Matrix l k ℚ)

include h in
lemma retract_pass {T : Hall} (f : Pass T L.J) :
    B.x.comp (j.comp f.toHom) = (L.u.comp f).toHom := by
  change (B.x.comp j).comp f.toHom = _
  rw [h.1]
  rfl

def Comparisons : Prop :=
  ∀ (T : Hall) (f : Pass T L.J) (pf : f.Pointed), f.Principal →
    ∀ (m : ℕ) (A : T.Mark → Matrix (Fin m) (n × Fin 2) ℂ)
      (G : Bank.Rows (b := B.toCurveInduction) (j.comp f.toHom) (R.pair W) A)
      (F : G.Frame),
      F.panel.Sound → Moderate F.panel.P →
      ∀ Z : Cusp.ClockRows B.toCurveInduction (j.comp f.toHom) G.zero W,
      let b := Graph.carry a pf (o' := j.comp f.toHom) rfl G.zero
      let N := M.pull ((v.comp L.u).comp f)
      WeakColumns R G (L.retract_pass h f) Z b F N i p ∧
      ∀ (D : Hall) (w : Pass D T) (pw : w.Pointed), DenseFinite w → w.ψ.Etale →
        Acts b V N.toArithmeticSystem (fun x y => (x,y) ∈ spanGraph E) w pw →
        EventuallyUnit (F.panel.pull w)

end JSP1045.Prym.LogChange
