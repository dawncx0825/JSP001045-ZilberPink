import JSP1045.PrymArcRow
import JSP1045.PrymTurnExact

/-! A rational row intertwiner for equal inertia respects the projected
monodromy filtration, including all nonpositive steps. -/
noncomputable section
set_option maxHeartbeats 265000
namespace JSP1045.Prym.Bank.ImageAt
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems MumfordTate.Spec
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart Filter _root_.Topology
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]
variable {n m : Type} [DecidableEq n] [Fintype n] [Fintype m]
    {S J : Hall} {b : CurveInduction S} {o : Hom J b.Y.H}
    {V : Coeff (H b) n} {x y : J.Pt} {A B : Matrix m n ℂ}
    {z : o.ψ b.t = 0}

def weight {y : b.Y.Pt} (R : ImageAt b y V A) (p : ℤ) :=
  (mw R.N p).map (R.β.map η).mulVecLin

variable [Current] (R : ImageAt b (o.pt x) V A) (W : ImageAt b (o.pt y) V B)
    (eq : ∀ s t e, V.P t = GeneralLinearGroup.map η (V.shift s t e) * V.P s)
    (v : Arc b o z x) (w : Arc b o z y)

include eq in
theorem weight_map (same : V.tr _ _ v.inertia = V.tr _ _ w.inertia)
    (L : Matrix m m ℚ) (link : L * R.row v = W.row w) (p : ℤ) :
    (R.weight p).map (L.map η).mulVecLin ≤ W.weight p := by
  let T := ((R.faces.mark v.once.approach)⁻¹ * R.faces.mark v.approach).val
  have t : (V.tr _ _ v.inertia).val = T.map ρ :=
    congrArg Units.val (v.formula v.once V eq R.faces R.nil)
  have k := (w.inertia_weight V eq W.faces W.nil W.β W.kill W.weight (fun _ => le_rfl) T
    ((congrArg Units.val same).symm.trans t)).2
  unfold weight
  rw [← Submodule.map_comp,← mulVecLin_mul,← Matrix.map_mul]
  refine weight_le_of_turn R.nil (L * R.β) ?_ W.weight ?_
    (R.faces.mark v.approach) T (v.inertia_exp V eq R.faces R.nil T t) ?_ p
  · rw [Matrix.map_mul,Matrix.mul_assoc,R.kill,Matrix.mul_zero]
  · exact fun i j h => Submodule.map_mono (mw_mono W.N h)
  intro i
  rw [Matrix.mul_assoc,show L * (R.β * (R.faces.mark v.approach).val) = _ from link]
  exact k i

include eq in
theorem weight_eq [DecidableEq m] (same : V.tr _ _ v.inertia = V.tr _ _ w.inertia)
    (link : R.row v = W.row w) : R.weight = W.weight := by
  have le (p) := R.weight_map W eq v w same 1 (by rw [Matrix.one_mul,link]) p
  have ge (p) := W.weight_map R eq w v same.symm 1 (by rw [Matrix.one_mul,link]) p
  funext p
  apply le_antisymm
  · simpa using le p
  simpa using ge p

end JSP1045.Prym.Bank.ImageAt
#print axioms JSP1045.Prym.Bank.ImageAt.weight_map
#print axioms JSP1045.Prym.Bank.ImageAt.weight_eq
