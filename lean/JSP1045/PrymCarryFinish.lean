import JSP1045.PrymMarkCurveTest
import JSP1045.PrymCarryContinuous
import JSP1045.PrymCarryGlobal

/-! Dyadic transport makes the rational rows identical in each moving
chart. This yields continuity on the entire marking space. -/
noncomputable section
set_option maxHeartbeats 300000
namespace JSP1045.Prym.Bank
open Matrix Function Filter _root_.Topology
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart FlagGeneration.CurveDetection
open scoped unitInterval
local notation "η" => algebraMap ℚ ℂ
variable [Current] {n m : Type} [DecidableEq n] [Fintype n] [Fintype m] [DecidableEq m]
    {S J : Hall} {b : CurveInduction S} {o : Hom J b.Y.H}
    {V : Coeff (H b) n}

theorem Fixed.continuous {A : J.Mark → Matrix m n ℂ} {R : Rows (b:=b) o V A}
    {u : Arc b o R.zero (J.loc J.zero)} {K : Matrix m n ℚ_[2]} (f : Fixed R u K) :
    Continuous A := by
  obtain ⟨g,e⟩ := (b.x.comp o).exists_pass
  apply Fan.mark_test
  intro s
  obtain ⟨O,nb,q⟩ := patches e.symm u V s
  refine ⟨O,nb,fun p hp => ?_⟩
  obtain ⟨v,h,-,tr⟩ := q p hp
  apply period_cont (A:=A ∘ p) v (fun i => R.img (p i)) h
  intro i j
  have a := f (p i) (v i)
  rw [tr i j] at a
  have l := a.trans (f (p j) (v j)).symm
  have k := congrArg (fun M : Matrix m n ℚ_[2] =>
    M * (V.tr _ _ (u.up (v j) (J.rope (p j))))⁻¹.val) l
  apply Matrix.map_injective (algebraMap ℚ ℚ_[2]).injective
  simpa only [Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one] using k

end JSP1045.Prym.Bank
#print axioms JSP1045.Prym.Bank.Fixed.continuous
