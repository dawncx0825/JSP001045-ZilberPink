import JSP1045.SemiPrincipal

/-! A monomorphism on one principal chart is enough to transfer
moderate growth to the whole base. The inverse basis of the
auxiliary de Rham module is never used. -/
noncomputable section
namespace JSP1045.PanelGrowth

open Set Matrix
open OAI.NumberTheory.Transcendence Groups Geo
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi.GrowthData Coefficients

variable {H J : Hall} {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    {X : Panel 2 H n} {Y : Panel 2 H m} {Z : Panel 2 J m} {f : Pass J H}

theorem Upper.of_mono (q : X.Map Y) (hq : q.Mono) (h : Upper Y.P) : Upper X.P := by
  obtain ⟨B,b⟩ := minj_iff_leftInverse.mp hq
  intro S _ _ _ x cont sa g gr
  have pos := h x cont sa g gr
  refine ((Growth.mat_const (B.map (algebraMap ℚ ℂ))).mul (pos.mul (gr.mat q.dR))).congr ?_
  intro a
  simp only [q.comm, ← Matrix.mul_assoc, ← Matrix.map_mul,b]
  simp

theorem principal_semi (hv : X.Sound) (hf : f.Principal)
    (h : Moderate (X.pull f).P) : SemiBound H (frameSize X.P) := by
  apply Upper.principal_semi hv hf
  intro S _ _ _ x cont sa g gr
  exact (h x cont sa g gr).1

theorem principal_moderate (hv : X.Sound) (hi : X.BettiIntegral) (hf : f.Principal)
    (h : Moderate (X.pull f).P) : Moderate X.P :=
  SemiBound.moderate hv hi (principal_semi hv hf h)

theorem principal_mono_semi (hv : X.Sound) (hf : f.Principal)
    (q : (X.pull f).Map Z) (hq : q.Mono) (h : Moderate Z.P) :
    SemiBound H (frameSize X.P) := by
  apply Upper.principal_semi hv hf
  apply Upper.of_mono q hq
  intro S _ _ _ x cont sa g gr
  exact (h x cont sa g gr).1

theorem principal_mono_moderate (hv : X.Sound) (hi : X.BettiIntegral) (hf : f.Principal)
    (q : (X.pull f).Map Z) (hq : q.Mono) (h : Moderate Z.P) : Moderate X.P :=
  SemiBound.moderate hv hi (principal_mono_semi hv hf q hq h)

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.principal_mono_semi
#print axioms JSP1045.PanelGrowth.principal_mono_moderate
