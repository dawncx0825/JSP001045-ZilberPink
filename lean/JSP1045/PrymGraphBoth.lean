import JSP1045.PrymGraphTake
import JSP1045.PrymFilFrames

/-! Both systems of regular columns can be chosen independently
of the arithmetic characters and of all subsequent frame choices. -/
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

theorem from_samples (G : (n → ℚ) → (l → ℚ) → Prop)
    (gv : V.Good) (base : Injective S.a.toRingHom)
    (eq : ∀ x y, G x y ↔ ∃ u, i *ᵥ u = x ∧ p *ᵥ u = y)
    {N : Matrix (Fin 2) (Fin 2) ℂ} {A : GL (Fin 2) ℂ}
    (nm : N^2 = 0)
    (hw : ∀ y : B.Y.Pt, y B.t = 0 → FaceLimit B.toCurveInduction y W.P N A)
    (rel : N * A.val = A.val * Cusp.N)
    (grades : ∀ i, 0 ≤ V.grade i ∧ V.grade i ≤ 1) (g₀ : W.grade 0 = 1) (g₁ : W.grade 1 = 0)
    (graph : L.Samples h M v a P i p D E) (unit : L.UnitSamples h M v a P G)
    (C : Factor S) :
    (L.twist C).Comparisons (L.twist_focus C h) W M v a G i p := by
  have g := Samples.twist L h M v a P i p D E C graph
  have u := UnitSamples.twist L h M v a G P C unit
  have ok := C.good_first B gv
  have out := UnitSamples.unitsAtFrames (L.twist C) (L.twist_focus C h) W M v a G i p P
    ok eq graph.1.mono nm hw rel grades g₀ g₁ u
  intro T f pf op m X R' F sf modf Z
  exact ⟨Samples.take (L.twist C) (L.twist_focus C h) M v a P i p D E W pf F Z op base ok
    grades g₀ g₁ g,out T f pf op m X R' F sf modf Z⟩

end JSP1045.Prym.LogChange
#print axioms JSP1045.Prym.LogChange.from_samples
