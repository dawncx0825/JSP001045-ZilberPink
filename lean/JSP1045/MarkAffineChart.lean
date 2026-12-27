import JSP1045.MarkMoved
import JSP1045.PanelAffine
import JSP1045.PanelGrowth
import OAI.AlgebraicGeometry.ZilberPink.Period.PlusTateGood

/-! Affine charts for a marked geometric panel. The dual has a fixed
Tate summand and maps to the moving marked homology at every
geometrically presented point, including conjugate fibers. -/
noncomputable section
namespace JSP1045.BettiFrame.Family

open AlgebraicGeometry CategoryTheory Matrix Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open Cell Geo MumfordTate SFT PanelGauge
open OAI.AlgebraicGeometry.ZilberPink.Period
open OAI.AlgebraicGeometry.ZilberPink.Coefficients
open OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration

variable [Geo.Mixed] [FrameMixed] [Resolution] [Geo.Extraction]
    {H : Hall} {n : Type} [Fintype n] [DecidableEq n] {V : Panel 2 H n}
    {P : SNC H.A} {y : Option (Fin 1) → (base (Sp H.A) ⟶ P.U)}
    {m : Marking H n (P.U.markCell y) 1}

theorem marked_affine_chart (hm : m.DefinesRail V.toHodgeSystem)
    (hv : V.Sound) (hp : Moderate V.P) (hi : Complex.I ∈ H.E) (s : H.Mark) :
    ∃ (K : Hall) (u : Pass K H) (r : H.A) (C : GL n ℚ) (D : GL n K.A)
      (J : Hall) (f : Pass J K) (i : FI)
      (b : Box (n := FI.of n) i ((panel (V.dual.pull u) C D).pull f)),
      u.Inlet r ∧ u.lift K.zero = s ∧
      f.ψ.Etale ∧ f.ψ.Finite ∧ f.lift J.zero = K.zero ∧ Function.Surjective f.lift ∧
      b.X.Good ∧ b.X.plusTate.Good ∧ b.X.plusTate.HasTate ∧
      ∀ (t : J.Mark) {G : AGp (Sp ℂ)} (d : G.SemiData) (x : G.ratPt) (v : LieG G),
      Presents d P y (u.lift (f.lift t)) x → G.exp q v = x →
      ∃ A : Matrix (Option (Index G)) b.X.plusTate.n ℂ,
        Function.Surjective A.mulVecLin ∧
        (b.X.plusTate.V.fiber t).IsHom ((data d).homology.markedMHS v) A := by
  letI : GeometricPeriods.Tin := GeometricPeriods.Tin.of_prerequisites
  letI : Clarity := Clarity.of_prerequisites
  letI : HorizontalClosure := HorizontalClosure.of_prerequisites
  obtain ⟨K,u,r,C,D,J,f,i,b,hu,hs,et,fin,eq,surj,hb,-⟩ :=
    panel_affine (V := V.dual) hv.dual (PanelGrowth.dual (X := V) hp) s
  refine ⟨K,u,r,C,D,J,f,i,b,hu,hs,et,fin,eq,surj,hb,hb.plusTate (f.le (u.le hi)),b.X.plusTate_hasTate,?_⟩
  intro t G d x v h e
  exact h.moved_compat e (hm.mhs _) C (MHS.step Unit (-1))

end JSP1045.BettiFrame.Family
#print axioms JSP1045.BettiFrame.Family.marked_affine_chart

