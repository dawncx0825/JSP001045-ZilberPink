import JSP1045.PrymFilSound
import JSP1045.PrymFocusComparison

/-! The full comparison keeps the actual quotient frame and rows.
One can therefore perform a further arithmetic or Hodge construction
in their coordinates without reconstructing the edge comparisons. -/
noncomputable section
set_option maxHeartbeats 630000
namespace JSP1045.Prym.LogChange
open Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Period Jacobi Coefficients FlagGeneration.CurveDetection
open HallTile MumfordTate.Spec Lattice.Chart Tangent Transport
attribute [local instance] Tangent.Edge.current
variable [GeometricPeriods.Tin] {S : Hall} {α : Type} [Fintype α]
    {n : Type} [DecidableEq n] [Fintype n]
    {B : FreeBase (hallChart S) α} {V : Coeff B.star.U.H n}
    {R : Model B.toCurveInduction V} (L : LogChange B V R)
    {j : Hom L.J B.Y.H} {W : Coeff B.star.U.H (Fin 2)}
    {M : Matrix (Fin 2) (Fin 2) ℂ} {E : GL (Fin 2) ℂ}

def FrameRegular (j : Hom L.J B.Y.H) (W : Coeff B.star.U.H (Fin 2)) : Prop :=
  ∀ (T : Hall) (f : Pass T L.J), f.Pointed → f.Principal →
  ∀ (m : ℕ) (A : T.Mark → Matrix (Fin m) (n × Fin 2) ℂ)
    (G : Bank.Rows (b := B.toCurveInduction) (j.comp f.toHom) (R.pair W) A)
    (F : G.Frame), (∃ ω, F.panel.Fits ω) ∧ Moderate F.panel.P

def FullyCompared (j : Hom L.J B.Y.H) (W : Coeff B.star.U.H (Fin 2)) : Prop :=
  ∃ (T : Hall) (f : Pass T L.J) (C : FreeBase (hallChart T) α)
    (d : Hom C.Y.H L.C.Y.H) (a : Pass C.star.U.H L.C.star.U.H)
    (D : GL (n × Fin 2) C.star.U.A) (m : ℕ)
    (A : T.Mark → Matrix (Fin m) (n × Fin 2) ℂ)
    (G : Bank.Rows (b := B.toCurveInduction) (j.comp f.toHom) (R.pair W) A)
    (F : G.Frame),
    f.Pointed ∧ f.Principal ∧ L.C.Cartesian f.toHom C d a ∧
    ShiftGE (V.tensor W).plus.grade (V.tensor W).plus.grade 0 D.val ∧
    F.panel.Sound ∧ Moderate F.panel.P ∧ Comparison F.panel C.toCurveInduction
      ((((V.tensor W).plus.pull L.a).pull a).basisChange D)

theorem fully_compared (h : L.Focus j) (gv : V.Good) (gw : W.Good)
    (wt : (V.tensor W).plus.w = 0) (nm : IsNilpotent M)
    (hw : ∀ y : B.Y.Pt, y B.t = 0 → FaceLimit B.toCurveInduction y W.P M E)
    (rel : M * E.val = E.val * Cusp.N) (along : Along B.toCurveInduction W)
    (g : ∀ i, 0 ≤ V.grade i ∧ V.grade i ≤ 1) (a₀ : W.grade 0 = 1) (a₁ : W.grade 1 = 0)
    (reg : L.FrameRegular j W) : L.FullyCompared j W := by
  obtain ⟨T,f,m,A,G,pt,pr,⟨F⟩⟩ := L.full_frame h gv gw wt nm hw rel
  obtain ⟨fits,growth⟩ := reg T f pt pr m A G F
  have snd := L.frame_sound F h gv nm hw rel g a₀ a₁ fits
  obtain ⟨C,d,a,ca⟩ := L.C.cartesian f.toHom pr.etale
  obtain ⟨D,fil,eq⟩ := L.tensor_frame W a
  refine ⟨T,f,C,d,a,D,m,A,G,F,pt,pr,ca,fil,snd,growth,?_,?_⟩
  · intro p hp z hz y lim rat
    exact L.mild gv along ca _ eq (p := p) (z := z) (y := y) ⟨hp,hz,lim,rat⟩
  exact L.edges_of_one ca h gv gw snd.cont F.single D eq

variable {L}

theorem FullyCompared.compared (u : L.FullyCompared j W) : Compared L W := by
  obtain ⟨T,f,C,d,a,D,m,A,G,F,pt,pr,ca,fil,snd,_,cmp⟩ := u
  exact ⟨T,f,C,d,a,D,m,F.panel,pt,pr,ca,fil,snd.cont,cmp⟩

end JSP1045.Prym.LogChange
#print axioms JSP1045.Prym.LogChange.fully_compared
