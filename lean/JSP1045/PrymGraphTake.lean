import JSP1045.PrymGraphSamples
import JSP1045.PrymGraphCollection

/-! Generic untwisted graph comparisons give the algebraic columns
for every further marked frame. -/
noncomputable section
set_option maxHeartbeats 400000
namespace JSP1045.Prym.LogChange
open Matrix Function OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Period Jacobi Coefficients FlagGeneration.CurveDetection
open HallTile MumfordTate.Spec Lattice.Chart Tangent Transport Graph Near
attribute [local instance] Tangent.Edge.current
variable {S H : Hall} {α : Type} [Fintype α] {n l k d : Type}
    [DecidableEq n] [Fintype n] [DecidableEq l] [Fintype l] [Fintype k] [DecidableEq k] [Fintype d]
    {B : FreeBase (hallChart S) α} {V : Coeff B.star.U.H n}
    {R : Model B.toCurveInduction V} (L : LogChange B V R)
    {j : Hom L.J B.Y.H} (h : L.Focus j)
    (M : Panel 2 H l) (v : Pass S H)
    (a : MarkedRay B.star.U.H (Bank.basicEdge B.toCurveInduction j h.2.1)
      (L.J.loc L.J.zero).toRingHom)
    (P : Matrix n n ℚ) (i : Matrix n k ℚ) (p : Matrix l k ℚ)
    (D : Matrix n d L.J.A) (E : Matrix l d L.J.A)

variable (W : Coeff B.star.U.H (Fin 2))
    {T : Hall} {f : Pass T L.J} (pf : f.Pointed) {m : Type} [Fintype m] [DecidableEq m]
    {A : T.Mark → Matrix m (n × Fin 2) ℂ}
    {G : Bank.Rows (b := B.toCurveInduction) (j.comp f.toHom) (R.pair W) A}
    (F : G.Frame) (Z : Cusp.ClockRows B.toCurveInduction (j.comp f.toHom) G.zero W)

theorem Samples.take (op : f.Principal) (inj : Injective S.a.toRingHom)
    (gv : V.Good) (grades : ∀ i, 0 ≤ V.grade i ∧ V.grade i ≤ 1)
    (g₀ : W.grade 0 = 1) (g₁ : W.grade 1 = 0) (sample : L.Samples h M v a P i p D E) :
    WeakColumns R G (L.retract_pass h f) Z (carry a pf (o' := j.comp f.toHom) rfl G.zero)
      F (M.pull ((v.comp L.u).comp f)) i p := by
  have gt := generic_zero (L.op.comp op) (L.pt.comp pf) inj
  rw [Panel.pull_comp M (v.comp L.u) f]
  refine collection R G (L.retract_pass h f) Z F _ (D.map f.ψ) (E.map f.ψ)
    gv grades g₀ g₁ gt _ (sample.1.baseChange f pf (L.retract_pass h f) G.zero) ?_
  intro s hs
  obtain ⟨b,q,N,I,J,u⟩ := sample.2 (f.lift s) (generic_lift op hs)
  exact ⟨_,q,N,I,J,u.baseChange f (t := s) rfl (L.retract_pass h f) G.zero⟩

end JSP1045.Prym.LogChange
#print axioms JSP1045.Prym.LogChange.Samples.take
