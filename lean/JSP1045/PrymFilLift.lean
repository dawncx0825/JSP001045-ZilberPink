import JSP1045.PrymFilEnd
import JSP1045.PrymFilPeriod
import JSP1045.PrymComparisonRaw

/-! Algebraic clock residue on the chosen de Rham quotient. A unit
after any change of base guarantees a nonempty weight-zero image. -/
noncomputable section
set_option maxHeartbeats 350000
namespace JSP1045.Prym.TwoStep
open Matrix Function OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric Period
open Lattice.Chart LegendreFamily FlagGeneration.CurveDetection
open scoped Kronecker
local notation "η" => algebraMap ℚ ℂ
variable {S D U : Hall} {b : CurveInduction S} {o : Hom D b.Y.H}
    {n m : Type} [DecidableEq n] [Fintype n] [Fintype m] [DecidableEq m]

theorem unit_weight {X : Panel 2 D m} (g : Pass U D) (s : D.Mark)
    (u : HasUnit (m := FI.of m) (X.pull g)) : (X.fiber s).W 0 ≠ ⊥ := by
  obtain ⟨f,hf⟩ := u
  let t := U.zero
  have a : (1 : Unit → ℂ) ∈ ((Panel.tate 2 U 0).fiber t).W 0 := by
    change _ ∈ stepW _ (-0 + -0) 0
    simp [stepW]
  have e : f.β.map η *ᵥ (1 : Unit → ℂ) ∈ (X.fiber (g.lift t)).W 0 :=
    (f.morph t).map_W 0 ⟨_,a,rfl⟩
  intro h
  rw [X.weight (g.lift t) s,h,Submodule.mem_bot] at e
  exact one_ne_zero ((f.β.injective_mulVec_map_iff η).mpr hf (e.trans (Matrix.mulVec_zero _).symm))

theorem pull_tate {X : Panel 2 D m} (g : Pass U D)
    (h : ∃ f : (Panel.tate 2 D 1).Map (X.dual.tensor X), f.Mono) :
    ∃ (e : TensorExpr) (u : (Panel.tate 2 U 1).Map (pan (X.pull g) e)), u.Mono := by
  obtain ⟨f,hf⟩ := h
  refine ⟨.tens (.dual .x) .x,?_⟩
  rw [Panel.tate,← Panel.pull_powers g,← pull_pan]
  exact ⟨f.pull g,hf⟩

variable [Current] {V : Coeff (H b) (n × Ix)}
    {A : D.Mark → Matrix m (n × Ix) ℂ}
    {G : Bank.Rows (b := b) o V A}

theorem end_period (F : G.Frame) (L : Matrix m m ℚ)
    (act : ∀ s, A s * ((1 : Matrix n n ℂ) ⊗ₖ Cusp.residue 0) = tatePeriod⁻¹ • (L.map η * A s)) :
    ∃ P : Matrix m m D.A, ∀ s, (F.panel.P s).val * P.map (D.eval s) =
      tatePeriod⁻¹ • (L.map η * (F.panel.P s).val) := by
  let E := (1 : Matrix n n D.A) ⊗ₖ LogChange.clockR.map (algebraMap ℚ D.A)
  have eq (s) : E.map (D.eval s) = (1 : Matrix n n ℂ) ⊗ₖ Cusp.residue 0 := by
    unfold E
    rw [map_kron,Matrix.map_one _ (map_zero _) (map_one _),← LogChange.clockR_map]
    congr 1
    ext i j
    simp only [Matrix.map_apply,RingHom.map_rat_algebraMap]
  refine ⟨F.dR * E * F.split,fun s => ?_⟩
  rw [Matrix.map_mul,Matrix.map_mul,eq,← Matrix.mul_assoc,← Matrix.mul_assoc,F.period,act,
    Matrix.smul_mul,Matrix.mul_assoc]
  rfl

end JSP1045.Prym.TwoStep
#print axioms JSP1045.Prym.TwoStep.end_period
#print axioms JSP1045.Prym.TwoStep.unit_weight
