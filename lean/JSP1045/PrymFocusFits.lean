import JSP1045.PrymFocusModerate
import JSP1045.PrymAxisFits
import JSP1045.PrymFilComparison

/-! Discharge both regularity conditions on every full quotient frame. -/
noncomputable section
set_option maxHeartbeats 490000
namespace JSP1045.Prym.LogChange
open Matrix Function Filter _root_.Topology
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems IteratedPeriods MumfordTate.Spec
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric Transport
open Lattice.Chart FlagGeneration.CurveDetection Disk
variable [Current] [GeometricPeriods.Tin] {S : Hall} {α : Type} [Fintype α]
    {n : Type} [DecidableEq n] [Fintype n]
    {B : FreeBase (hallChart S) α} {V : Coeff B.star.U.H n}
    {R : Model B.toCurveInduction V} (L : LogChange B V R)
    {j : Hom L.J B.Y.H} {W : Coeff B.star.U.H (Fin 2)}
    {T : Hall} {m : Type} [DecidableEq m] [Fintype m]
    {f : Pass T L.J} {A : T.Mark → Matrix m (n × Fin 2) ℂ}
theorem frame_fits (h : L.Focus j) (good : (V.tensor W).plus.Good)
    {G : Bank.Rows (b := B.toCurveInduction) (j.comp f.toHom) (R.pair W) A}
    (F : G.Frame) : ∃ ω, F.panel.Fits ω := by
  obtain ⟨o,X,z,g,⟨P⟩⟩ := L.good_center (f := f) h good G
  exact Disk.fits_quotient (b := L.C.toCurveInduction) z g F.cont P
    F.panel F.dR F.split F.right F.period

end JSP1045.Prym.LogChange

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

theorem frame_regular (h : L.Focus j) (good : (V.tensor W).plus.Good) : L.FrameRegular j W := by
  intro T f _ _ m A G F
  exact ⟨L.frame_fits (f := f) h good F,L.frame_moderate (f := f) h good F⟩

end JSP1045.Prym.LogChange
#print axioms JSP1045.Prym.LogChange.frame_regular
