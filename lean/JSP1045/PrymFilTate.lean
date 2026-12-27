import JSP1045.PrymFilAnchor
import JSP1045.PrymFilLift
import JSP1045.PrymFilLocal
import JSP1045.PrymFilClock

/-! A Tate arrow in the full cokernel's tensor algebra follows from
the ordinary unit arrow and square-zero Prym inertia on one basic ray.
No choice of a rational functional on the weight-two quotient is made. -/
noncomputable section
set_option maxHeartbeats 490000
namespace JSP1045.Prym.TwoStep
open Matrix Function OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric Period
open Lattice.Chart LegendreFamily FlagGeneration.CurveDetection Cusp
open scoped Kronecker
local notation "K" => ℚ_[2]
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ K
variable [Current] {S D U : Hall} {b : CurveInduction S} {o : Hom D b.Y.H}
    {g : Pass D S} {W : Coeff (H b) Ix}
    {n m : Type} [DecidableEq n] [Fintype n] [Fintype m] [DecidableEq m]
    {V : Coeff (H b) n} (R : Model b V)
    {A : D.Mark → Matrix m (n × Ix) ℂ}
    (G : Bank.Rows (b := b) o (R.pair W) A)
    (r : b.x.comp o = g.toHom) (Z : ClockRows b o G.zero W)
    {s : D.Mark}
    (v : MarkedRay (H b) (Bank.basicEdge b o G.zero) (D.loc s).toRingHom)
    {M : Matrix Ix Ix ℂ} {E : GL Ix ℂ}

include r Z in
theorem tate (F : G.Frame) (gv : V.Good)
    (short : ∀ t, (F.fiber t).F 0 = ⊤ ∧ (F.fiber t).F 2 = ⊥)
    (nil : M^2 = 0) (rel : M * E.val = E.val * Cusp.N)
    (hw : ∀ t, FaceLimit b (o.pt (D.loc t)) W.P M E)
    (hv : ∀ t, ∃ (N : Matrix n n ℂ) (C : GL n ℂ), IsNilpotent N ∧
      FaceLimit b (o.pt (D.loc t)) R.localCoeff.P N C)
    (P : Matrix n n ℚ) (sq : P * P = 0)
    (p : (V.tr _ _ v.inertia).val = 1 + P.map ρ)
    (j : Pass U D) (unit : HasUnit (m := FI.of m) (F.panel.pull j)) :
    ∃ (e : TensorExpr) (u : (Panel.tate 2 U 1).Map (pan (F.panel.pull j) e)), u.Mono := by
  obtain ⟨L,k,w₀,w₁⟩ := anchor R G r v F gv P sq p Z
  have nz : L ≠ 0 := by
    intro l
    apply unit_weight j s unit
    change (F.fiber s).W 0 = ⊥
    rw [← w₀,l,Matrix.map_zero _ (map_zero _),Matrix.mulVecLin_zero,LinearMap.range_zero]
  have act (t : D.Mark) : A t * ((1 : Matrix n n ℂ) ⊗ₖ Cusp.residue 0) =
      tatePeriod⁻¹ • (L.map η * A t) := by
    obtain ⟨i⟩ := Bank.basic_exists o G.zero (D.loc t)
    have c := carry R G r Z v i F k
    obtain ⟨B,e,_,_,log⟩ := clock_data R G r Z i
    obtain ⟨N,C,nm,lim⟩ := hv t
    apply row_mark (Bank.basicArc r i) (hw t) R (G.img t) gv Z.good nil rel e nm lim L
    apply Matrix.map_injective (algebraMap ℚ K).injective
    dsimp only
    rw [Matrix.map_mul,Matrix.map_mul,map_kron,Matrix.map_one _ (map_zero _) (map_one _),log]
    exact c
  obtain ⟨T,comm⟩ := end_period F L act
  exact pull_tate j (end_tate F.panel (fun s => (short s).1) (fun s => (short s).2)
    L T nz s w₀.le w₁ (transport R G r Z v F k) comm)

end JSP1045.Prym.TwoStep
#print axioms JSP1045.Prym.TwoStep.tate
