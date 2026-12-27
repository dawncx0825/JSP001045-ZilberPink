import JSP1045.PrymFilRank
import JSP1045.PrymFilProject
import JSP1045.PrymFilClock

/-! Soundness of a focused, coupled Prym quotient on its initial
frame chart, once the period matrix solves the connection. -/
noncomputable section
set_option maxHeartbeats 370000
namespace JSP1045.Prym
open Matrix
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems IteratedPeriods MumfordTate.Spec
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric Transport
open Lattice.Chart FlagGeneration.CurveDetection Disk

variable {n m : Type} [DecidableEq n] [Fintype n] [Fintype m] [DecidableEq m]
    [Current] [GeometricPeriods.Tin] {S T : Hall}

theorem Bank.Rows.Frame.sound_two_step {b : CurveInduction S} {o : Hom T b.Y.H}
    {V : Coeff (H b) n} {A : T.Mark → Matrix m n ℂ} {G : Bank.Rows (b := b) o V A}
    (F : G.Frame)
    (short : ∀ s, (F.fiber s).F 0 = ⊤ ∧ (F.fiber s).F 2 = ⊥)
    (fits : ∃ ω, F.panel.Fits ω) : F.panel.Sound := by
  have lo (s) : (F.panel.fiber s).F 0 = ⊤ := (short s).1
  have hi (s) : (F.panel.fiber s).F 2 = ⊥ := (short s).2
  exact ⟨F.panel_cont,fits,fun p => F.projectors p (TwoStep.rank F.panel lo hi p),
    TwoStep.griff F.panel lo hi⟩

namespace LogChange
variable {α : Type} [Fintype α]
    {B : FreeBase (hallChart S) α} {V : Coeff B.star.U.H n}
    {R : Model B.toCurveInduction V} (L : LogChange B V R)
    {j : Hom L.J B.Y.H} {W : Coeff B.star.U.H (Fin 2)}
    {M : Matrix (Fin 2) (Fin 2) ℂ} {E : GL (Fin 2) ℂ}
    {f : Pass T L.J} {A : T.Mark → Matrix m (n × Fin 2) ℂ}
    {G : Bank.Rows (b := B.toCurveInduction) (j.comp f.toHom) (R.pair W) A}

theorem frame_sound (F : G.Frame) (h : L.Focus j) (gv : V.Good) (nm : IsNilpotent M)
    (hw : ∀ y : B.Y.Pt, y B.t = 0 → FaceLimit B.toCurveInduction y W.P M E)
    (rel : M * E.val = E.val * Cusp.N)
    (g : ∀ i, 0 ≤ V.grade i ∧ V.grade i ≤ 1) (a : W.grade 0 = 1) (b : W.grade 1 = 0)
    (fits : ∃ ω, F.panel.Fits ω) : F.panel.Sound :=
  F.sound_two_step (L.row_bounds F h gv nm hw rel g a b) fits

end LogChange
end JSP1045.Prym
#print axioms JSP1045.Prym.LogChange.frame_sound
