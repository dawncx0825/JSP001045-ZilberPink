import JSP1045.PrymFocusCharacter

/-! Consume the framed comparison and retain exactly the geometric
subquotient problem over an arbitrary further étale base change. -/
noncomputable section
set_option maxHeartbeats 570000
namespace JSP1045.Prym.LogChange
open Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Period Jacobi Coefficients FlagGeneration.CurveDetection
open HallTile MumfordTate.Spec Lattice.Chart Tangent Transport
attribute [local instance] Tangent.Edge.current
variable {S H : Hall} {α : Type} [Fintype α] {n l : Type}
    [DecidableEq n] [Fintype n] [DecidableEq l] [Fintype l]
    {B : FreeBase (hallChart S) α} {V : Coeff B.star.U.H n}
    {R : Model B.toCurveInduction V} (L : LogChange B V R)
    {j : Hom L.J B.Y.H} {W : Coeff B.star.U.H (Fin 2)}

def OnFrames (h : L.Focus j) (W : Coeff B.star.U.H (Fin 2)) (M : Panel 2 H l)
    (v : Pass S H) : Prop :=
  ∀ (T : Hall) (f : Pass T L.J), f.Pointed → f.Principal →
    ∀ (m : ℕ) (A : T.Mark → Matrix (Fin m) (n × Fin 2) ℂ)
      (G : Bank.Rows (b := B.toCurveInduction) (j.comp f.toHom) (R.pair W) A)
      (F : G.Frame),
      F.panel.Sound → Moderate F.panel.P →
      Cusp.ClockRows B.toCurveInduction (j.comp f.toHom) (L.zero_comp h.2.1 f) W →
      DirectDiagram F.panel M ((v.comp L.u).comp f)

theorem cut {M : Panel 2 H l} {v : Pass S H} (h : L.Focus j)
    (cf : L.FullyCompared j W)
    (clock : ∀ (D : Hall) (g : Pass D S) (o : Hom D B.Y.H)
      (z : o.ψ B.t = 0), B.x.comp o = g.toHom →
      Nonempty (Cusp.ClockRows B.toCurveInduction o z W))
    (build : L.OnFrames h W M v) :
    LimitCut L.C (((V.tensor W).plus).pull L.a) M (v.comp L.u) := by
  obtain ⟨T,f,C,d,a,D,m,A,G,F,pt,pr,ca,fil,snd,gr,cmp⟩ := cf
  have e : B.x.comp (j.comp f.toHom) = (L.u.comp f).toHom := by
    change (B.x.comp j).comp f.toHom = _
    rw [h.1]
    rfl
  obtain ⟨clocked⟩ := clock T (L.u.comp f) _ (L.zero_comp h.2.1 f) e
  exact Comparison.direct_limit (X := (V.tensor W).plus.pull L.a) (C := C) (a := a)
    (D := D) cmp ca (DenseFinite.principal pr) fil snd gr (build T f pt pr m A G F snd gr clocked)

end JSP1045.Prym.LogChange
#print axioms JSP1045.Prym.LogChange.cut
