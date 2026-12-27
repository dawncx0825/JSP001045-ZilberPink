import JSP1045.PrymArcJointLimit
import JSP1045.PrymArcRecover
import JSP1045.PrymArcConst

/-! Rational comparison rows are constant on an interval of arcs
with a marked lifting and constant inertia. -/
noncomputable section
set_option maxHeartbeats 380000
namespace JSP1045.Prym.Bank
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart Filter _root_.Topology Set FlagGeneration.CurveDetection
open scoped unitInterval Matrix.Norms.Elementwise
local notation "η" => algebraMap ℚ ℂ
local notation "tail" => 𝓝[>] (0:I)
variable [Current] {S J : Hall} {b : CurveInduction S} {o : Hom J b.Y.H}
    {z : o.ψ b.t = 0} {x : I → J.Pt}
    {n m : Type} [DecidableEq n] [Fintype n] [Fintype m] {V : Coeff (H b) n}
    (eq : ∀ s t e, V.P t = GeneralLinearGroup.map η (V.shift s t e) * V.P s)
    (v : ∀ s, Arc b o z (x s)) (h : Across v)
    {A : I → Matrix m n ℂ} (R : ∀ s, ImageAt b (o.pt (x s)) V (A s))
    (c : Continuous A) (same : ∀ s t, V.tr _ _ (v s).inertia = V.tr _ _ (v t).inertia)
include h c eq same

lemma rows_cont : Continuous (fun s => ((R s).row (v s)).map η) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  let U := (R a).unit v
  let P (p : I × I) := U⁻¹ * (waveUnit (R a).N (-(v p.1).ray.z p.2) *
    U * V.P ((v p.1).lift p.2))
  have t : Tendsto P ((𝓝 a) ×ˢ tail) (𝓝 (U⁻¹ * (R a).C)) :=
    tendsto_const_nhds.mul ((R a).joint v h)
  apply Fan.recover _ A P _ t c.continuousAt
  · intro s
    have kill : ((R s).row (v s)).map η * U⁻¹.val * (R a).N = 0 :=
      (R a).common_kill (v a) (v s) (R s) eq (same a s)
    have fixed (u : ℂ) : ((R s).row (v s)).map η * U⁻¹.val * (waveUnit (R a).N u).val =
        ((R s).row (v s)).map η * U⁻¹.val := by
      change ((R s).row (v s)).map η * U⁻¹.val * wave (R a).N u = _
      rw [wave,exp_fixed_iff ((R a).nil.smul _),Matrix.mul_smul,kill,smul_zero]
    apply ((R s).cmp (v s)).congr
    intro i
    simp only [P,Units.val_mul,← Matrix.mul_assoc,fixed]
    rw [Matrix.mul_assoc _ U⁻¹.val,Units.inv_mul,Matrix.mul_one]
  unfold ImageAt.row
  rw [Matrix.map_mul,Units.val_mul]
  change (R a).β.map η * U.val * (U⁻¹.val * (R a).C.val) = A a
  rw [Matrix.mul_assoc,← Matrix.mul_assoc U.val,Units.mul_inv,Matrix.one_mul,(R a).comparison]

theorem rows_equal (s t : I) : (R s).row (v s) = (R t).row (v t) := by
  have hc := rows_cont eq v h R c same
  let f u := ((R u).row (v u)).map η
  have r : f '' univ ⊆ range (fun M : Matrix m n ℚ => M.map η) := by
    rintro _ ⟨u,_,rfl⟩
    exact ⟨_,rfl⟩
  have : Countable (Matrix m n ℚ) := inferInstanceAs (Countable (m → n → ℚ))
  have e := (countable_range _).isTotallyDisconnected _ r
    (isPreconnected_univ.image f hc.continuousOn)
  exact Matrix.map_injective (algebraMap ℚ ℂ).injective
    (e ⟨s,mem_univ _,rfl⟩ ⟨t,mem_univ _,rfl⟩)

end JSP1045.Prym.Bank
#print axioms JSP1045.Prym.Bank.rows_equal
