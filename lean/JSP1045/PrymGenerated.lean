import JSP1045.SliceDominated
import JSP1045.PrymBoxedCover

/-! The ambient panel may be obtained directly from the span
criterion. This allows the varying bases of the smoothing. -/
noncomputable section
namespace JSP1045.HallTile
open AlgebraicGeometry CategoryTheory Function Module Matrix
open OAI.NumberTheory.Transcendence Cell Groups PeriodBounds GeometricFamilies MarkedSystems Geo SFT
open OAI.AlgebraicGeometry.ZilberPink Period DegreeEstimates Jacobi.PeriodGeneration
open Jacobi Coefficients FlagGeneration FlagRealization CurveDetection
open BettiFrame.Family PanelGauge
attribute [local instance] Tangent.Edge.current Prym.curve_criterion

variable {H J K L : Hall} {n l : Type} [Fintype n] [DecidableEq n] [Fintype l] [DecidableEq l]

def Generated (V : Panel 2 H n) : Prop :=
  ∃ (K : Hall) (g : Pass K H) (j : FI) (M : Panel 2 K j) (q : (V.pull g).Map M),
    DenseFinite g ∧ q.Mono ∧ ∃ (k : FI) (Y : Panel 2 K k),
      (Complex.I ∈ K.E → Prym.Boxed Y (Native RealizableData)) ∧ Prym.Extract Y M

theorem Generated.sub {V : Panel 2 H n} {A : Panel 2 J l} {f : Pass J H}
    (h : Generated A) (df : DenseFinite f)
    (p : (V.pull f).Map A) (hp : p.Mono) : Generated V := by
  obtain ⟨K,g,j,M,q,dg,hq,s⟩ := h
  refine ⟨K,f.comp g,j,M,?_⟩
  rw [Panel.pull_comp]
  exact ⟨q.comp (p.pull g),df.comp dg,Panel.Map.mono_comp hq hp,s⟩

theorem Generated.measured {V : Panel 2 L n} (hi : Complex.I ∈ L.E)
    (u : Pass H L) (C : GL n ℚ) (D : GL n H.A) (f : Pass J H)
    {i : FI} (v : Box (n := FI.of n) i ((panel (V.dual.pull u) C D).pull f))
    (good : v.X.Good) (w : MumfordTate.WeightCondition v.X.plusTate)
    (h : Generated (V.pull (u.comp f))) : Measured v.X.V := by
  obtain ⟨K,g,j,M,q,dg,hq,k,Y,box,ext⟩ := h
  have e : ∃ p : (V.pull (u.comp (f.comp g))).Map M, p.Mono := by
    rw [← Pass.comp_assoc, Panel.pull_comp]
    exact ⟨q,hq⟩
  obtain ⟨p,mp⟩ := e
  obtain ⟨z,mz⟩ := Prym.through_gauge u C D f g p mp
  exact measured_cover dg (Prym.boxed_cover (box (g.le (f.le (u.le hi)))) (f.le (u.le hi)) ext v good g z mz w)

end JSP1045.HallTile
#print axioms JSP1045.HallTile.Generated.measured
