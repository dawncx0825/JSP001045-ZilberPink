import JSP1045.PrymFocusGood
import JSP1045.PrymAxisQuotient

/-! Polynomial growth of the actual framed full cokernel. -/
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

theorem frame_moderate (h : L.Focus j) (good : (V.tensor W).plus.Good)
    {G : Bank.Rows (b := B.toCurveInduction) (j.comp f.toHom) (R.pair W) A}
    (F : G.Frame) : Moderate F.panel.P := by
  obtain ⟨o,X,z,g,⟨P⟩⟩ := L.good_center (f := f) h good G
  intro U _ _ _ x c a u v
  exact Disk.moderate_quotient (b := L.C.toCurveInduction) z g F.cont P
    F.panel.P F.dR F.split F.right F.period x c a u v

end JSP1045.Prym.LogChange
#print axioms JSP1045.Prym.LogChange.frame_moderate
