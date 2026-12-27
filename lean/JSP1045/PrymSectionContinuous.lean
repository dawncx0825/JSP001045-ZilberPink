import JSP1045.PrymSectionPanel

/-! Continuity of the framed quotient and surjectivity of the underlying period. -/
noncomputable section
set_option maxHeartbeats 320000
namespace JSP1045.Prym.Bank.Rows
open Matrix Function Filter _root_.Topology
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart FlagGeneration.CurveDetection
local notation "η" => algebraMap ℚ ℂ
variable {n m : Type} [DecidableEq n] [Fintype n] [Fintype m] [DecidableEq m]
    {S J : Hall} {b : CurveInduction S} {o : Hom J b.Y.H}
    {V : Coeff (H b) n} {A : J.Mark → Matrix m n ℂ} (R : Rows (b := b) o V A)

include R in
theorem surj (s : J.Mark) : Surjective (A s).mulVec := by
  rw [← (R.img s).comparison]
  have a := (Matrix.surjective_mulVec_map_iff _ η).mpr (R.onto s)
  intro v
  obtain ⟨w,rfl⟩ := a v
  obtain ⟨x,rfl⟩ := mulVec_surjective_iff_isUnit.mpr (R.img s).C.isUnit w
  exact ⟨x,by rw [mulVec_mulVec]⟩

variable [Current] {R}
theorem Frame.panel_cont (F : R.Frame) : Continuous F.panel.P := by
  have a : Continuous (fun x => (F.panel.P x).val) := by
    change Continuous (fun s => A s * F.split.map (J.eval s))
    exact F.cont.matrix_mul (continuous_matrix fun i j =>
      (Sol.continuous_apply (F.split i j)).comp J.loc.continuous)
  apply Units.continuous_iff.mpr
  refine ⟨a,?_⟩
  have c : Continuous (fun s => (F.panel.P s).val⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    exact (continuousAt_matrix_inv _ (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (F.panel.P s).det_ne_zero)).comp a.continuousAt
  simpa only [← Matrix.coe_units_inv] using c

end JSP1045.Prym.Bank.Rows
#print axioms JSP1045.Prym.Bank.Rows.Frame.panel_cont
