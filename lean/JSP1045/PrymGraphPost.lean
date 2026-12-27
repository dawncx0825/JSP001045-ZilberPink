import JSP1045.PrymFullCut

/-! Forgetting extra marked points can be done at the graph stage.
Only the pass to the final marked curve needs to be dense finite. -/
noncomputable section
set_option maxHeartbeats 340000
namespace JSP1045.Prym
open Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Period Jacobi Coefficients FlagGeneration.CurveDetection
open HallTile MumfordTate.Spec Lattice.Chart Tangent Transport
attribute [local instance] Tangent.Edge.current
variable {H S U T : Hall} {n l r : Type}
    [DecidableEq n] [Fintype n] [DecidableEq l] [Fintype l] [DecidableEq r] [Fintype r]
    {M : Panel 2 H l} {N : Panel 2 U r} {v : Pass S H} {w : Pass S U}
    (d : (M.pull v).Map (N.pull w)) (ep : d.Epi)

include ep in
theorem DirectDiagram.post {Y : Panel 2 T n} (f : Pass T S)
    (h : DirectDiagram Y M (v.comp f)) : DirectDiagram Y N (w.comp f) := by
  obtain ⟨D,g,dg,eg,u,⟨k,Q,a,b,ma,eb⟩,t⟩ := h
  have e : ∃ c : (M.pull ((v.comp f).comp g)).Map (N.pull ((w.comp f).comp g)), c.Epi := by
    rw [Panel.pull_comp,Panel.pull_comp N,Panel.pull_comp M,Panel.pull_comp N]
    exact ⟨(d.pull f).pull g,((d.pull f).pull_epi g).mpr ((d.pull_epi f).mpr ep)⟩
  obtain ⟨c,hc⟩ := e
  exact ⟨D,g,dg,eg,u,⟨k,Q,a,c.comp b,ma,Panel.Map.epi_comp hc eb⟩,t⟩

variable {α : Type} [Fintype α] {B : FreeBase (hallChart S) α}
    {V : Coeff B.star.U.H n} {R : Model B.toCurveInduction V} {L : LogChange B V R}
    {j : Hom L.J B.Y.H} {h : L.Focus j} {W : Coeff B.star.U.H (Fin 2)}

include ep in
theorem LogChange.OnFrames.post (b : L.OnFrames h W M v) : L.OnFrames h W N w := by
  intro T f pf op m A G F sx gr Z
  have a := b T f pf op m A G F sx gr Z
  rw [Pass.comp_assoc] at a ⊢
  exact a.post d ep _

end JSP1045.Prym
#print axioms JSP1045.Prym.LogChange.OnFrames.post
