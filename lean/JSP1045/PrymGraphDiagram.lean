import JSP1045.PrymDirectDiagram

/-! The unit can require one more finite étale refinement after
the common graph has been constructed. -/
noncomputable section
set_option maxHeartbeats 330000
namespace JSP1045.Prym.Graph
open Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Period Jacobi Coefficients FlagGeneration.CurveDetection
open Tangent HallTile
variable {H T U : Hall} {m l : Type} [Fintype m] [DecidableEq m] [Fintype l] [DecidableEq l]

def HasGraph (X : Panel 2 T m) (Y : Panel 2 T l) : Prop :=
  ∃ (k : FI) (Q : Panel 2 T k) (a : Q.Map X) (b : Q.Map Y), a.Mono ∧ b.Epi

theorem HasGraph.pull {X : Panel 2 T m} {Y : Panel 2 T l} (h : HasGraph X Y)
    (p : Pass U T) : HasGraph (X.pull p) (Y.pull p) := by
  obtain ⟨k,Q,a,b,i,j⟩ := h
  exact ⟨k,Q.pull p,a.pull p,b.pull p,(a.pull_mono _).mpr i,(b.pull_epi _).mpr j⟩

def EventuallyUnit (X : Panel 2 T m) : Prop :=
  ∃ (U : Hall) (p : Pass U T), DenseFinite p ∧ p.ψ.Etale ∧ HasUnit (m := FI.of m) (X.pull p)

def HasTate (X : Panel 2 T m) : Prop :=
  ∀ (U : Hall) (g : Pass U T), HasUnit (m := FI.of m) (X.pull g) →
    ∃ (e : TensorExpr) (a : (Panel.tate 2 U 1).Map (pan (n := FI.of m) (X.pull g) e)), a.Mono

theorem direct {X : Panel 2 T m} {M : Panel 2 H l} {v : Pass T H} {g : Pass U T}
    (dg : DenseFinite g) (eg : g.ψ.Etale) (hg : HasGraph (X.pull g) ((M.pull v).pull g))
    (hu : EventuallyUnit (X.pull g)) (ht : HasTate X) : DirectDiagram X M v := by
  obtain ⟨D,p,dp,ep,u⟩ := hu
  have b := hg.pull p
  rw [← Panel.pull_comp,← Panel.pull_comp,← Panel.pull_comp] at b
  rw [← Panel.pull_comp] at u
  exact ⟨D,g.comp p,dg.comp dp,PeriodBounds.ReturnBounds.etale_comp eg ep,u,b,ht _ _ u⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.direct
