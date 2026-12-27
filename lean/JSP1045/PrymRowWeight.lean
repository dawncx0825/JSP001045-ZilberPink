import JSP1045.PrymWeightTransport

/-! A rational pointwise relation on the limiting de Rham matrix
forces a corresponding relation on each ray, hence on weights. -/
noncomputable section
set_option maxHeartbeats 290000
namespace JSP1045.Prym.Bank.ImageAt
open Matrix Function Filter _root_.Topology
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart FlagGeneration.CurveDetection
open scoped unitInterval Matrix.Norms.Elementwise
local notation "η" => algebraMap ℚ ℂ
variable [Current] {n m : Type} [DecidableEq n] [Fintype n] [Fintype m] [DecidableEq m]
    {S J : Hall} {b : CurveInduction S} {o : Hom J b.Y.H}
    {V : Coeff (H b) n} {x y : J.Pt} {A B : Matrix m n ℂ}
    (R : ImageAt b (o.pt x) V A) (W : ImageAt b (o.pt y) V B)

theorem weight_shift (eq : ∀ s t e, V.P t = GeneralLinearGroup.map η (V.shift s t e) * V.P s)
    {z : o.ψ b.t = 0} (a : Arc b o z x) (e : x = y)
    (L : Matrix m m ℚ) (r : B = L.map η * A) (p : ℤ) :
    (R.weight p).map (L.map η).mulVecLin ≤ W.weight p := by
  subst y
  refine R.weight_map W eq a a rfl L (Eq.symm (W.unique a _ ?_)) p
  have c : Continuous (fun X : Matrix m n ℂ => L.map η * X) := continuous_const.matrix_mul continuous_id
  rw [r]
  refine ((c.tendsto A).comp (R.cmp a)).congr ?_
  intro i
  simp only [Function.comp_apply,Matrix.map_mul,Matrix.mul_assoc]

end JSP1045.Prym.Bank.ImageAt
#print axioms JSP1045.Prym.Bank.ImageAt.weight_shift
