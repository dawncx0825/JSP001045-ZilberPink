import JSP1045.PrymGraphGoals
import JSP1045.PrymGraphAtPull
import JSP1045.PrymFocusCharacter
import JSP1045.SliceActual

/-! The graph at a fixed mark and its witnesses at generic marks
can be constructed before either of the two arithmetic characters. -/
noncomputable section
set_option maxHeartbeats 400000
namespace JSP1045.Prym.LogChange
open Matrix Function OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Period Jacobi Coefficients FlagGeneration.CurveDetection
open HallTile MumfordTate.Spec Lattice.Chart Tangent Transport Graph Near
attribute [local instance] Tangent.Edge.current
variable {S H : Hall} {α : Type} [Fintype α] {n l k d : Type}
    [DecidableEq n] [Fintype n] [DecidableEq l] [Fintype l] [Fintype k] [Fintype d]
    {B : FreeBase (hallChart S) α} {V : Coeff B.star.U.H n}
    {R : Model B.toCurveInduction V} (L : LogChange B V R)
    {j : Hom L.J B.Y.H} (h : L.Focus j)
    (M : Panel 2 H l) (v : Pass S H)
    (a : MarkedRay B.star.U.H (Bank.basicEdge B.toCurveInduction j h.2.1)
      (L.J.loc L.J.zero).toRingHom)
    (P : Matrix n n ℚ) (i : Matrix n k ℚ) (p : Matrix l k ℚ)
    (D : Matrix n d L.J.A) (E : Matrix l d L.J.A)

def Samples : Prop :=
  AtPoint R (Bank.basicArc (b := B.toCurveInduction) h.1 a) (M.pull (v.comp L.u)) D E P i p ∧
  ∀ s : L.J.Mark, Injective (L.J.eval s) →
    ∃ b : MarkedRay B.star.U.H (Bank.basicEdge B.toCurveInduction j h.2.1)
      (L.J.loc s).toRingHom, ∃ (q : ℕ) (N : Matrix n n ℚ)
      (I : Matrix n (Fin q) ℚ) (J : Matrix l (Fin q) ℚ),
      AtPoint R (Bank.basicArc (b := B.toCurveInduction) h.1 b) (M.pull (v.comp L.u)) D E N I J

theorem at_twist (C : Factor S) {s : L.J.Mark}
    (b : MarkedRay B.star.U.H (Bank.basicEdge B.toCurveInduction j h.2.1) (L.J.loc s).toRingHom)
    (pt : AtPoint R (Bank.basicArc (b := B.toCurveInduction) h.1 b)
      (M.pull (v.comp L.u)) D E P i p) :
    AtPoint (C.model B R) (Bank.basicArc (b := B.toCurveInduction) h.1 b)
      (M.pull (v.comp L.u)) D E P i p := by
  refine ⟨pt.square,?_,pt.mono,pt.large,pt.shear,pt.lo,pt.hi,pt.w₀,pt.w₁,pt.periods⟩
  have m := pt.inertia
  rw [Bank.basic_inertia] at m
  rw [Bank.basic_inertia]
  exact (congrArg Units.val (Graph.unchanged b V C)).trans m

theorem Samples.twist (C : Factor S) (sample : L.Samples h M v a P i p D E) :
    (L.twist C).Samples (L.twist_focus C h) M v a P i p D E := by
  refine ⟨L.at_twist h M v P i p D E C a sample.1,?_⟩
  intro s hs
  obtain ⟨b,q,N,I,J,u⟩ := sample.2 s hs
  exact ⟨b,q,N,I,J,L.at_twist h M v N I J D E C b u⟩

lemma generic_zero {U T : Hall} {f : Pass T U} (op : f.Principal) (pf : f.Pointed)
    (gen : Injective U.a.toRingHom) : Injective (T.eval T.zero) := by
  rw [Hall.eval,T.loc_zero]
  exact principal_generic op pf (by rw [U.loc_zero];exact gen)

lemma generic_lift {U T : Hall} {f : Pass T U} (op : f.Principal)
    {s : T.Mark} (gen : Injective (T.eval s)) : Injective (U.eval (f.lift s)) := by
  rw [f.eval_lift]
  exact gen.comp op.injective

end JSP1045.Prym.LogChange
#print axioms JSP1045.Prym.LogChange.Samples.twist
#print axioms JSP1045.Prym.LogChange.generic_lift
