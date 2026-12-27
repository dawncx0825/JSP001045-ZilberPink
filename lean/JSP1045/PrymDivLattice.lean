import JSP1045.PrymDivSaturate
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.CorrectedPeriods

/-! Algebraic gauges for arbitrary meromorphic corrected periods.
The gauge denominator is a power of time, and the only extra
localization for its inverse is away from a single element which
does not vanish at the point defining the germ. -/
noncomputable section
set_option maxHeartbeats 120000
namespace JSP1045.Prym.Lattice
open Matrix Filter Topology
open OAI.NumberTheory.Transcendence OAI.AlgebraicGeometry.ZilberPink
open Coefficients FlagGeneration.LogLattice
open scoped Matrix.Norms.Operator

variable {A n : Type} [CommRing A] [DecidableEq n] [Fintype n]
    {t : A} {σ : A →+* ℂ} {e : ℂ → A →+* ℂ}
    {P : ℂ → GL n ℂ}

lemma Bound.power (m : ℕ) {l : ℕ} (neg : Ext (fun z => q z ^ l • ((P z)⁻¹).val)) :
    Bound (fun z => q z ^ m • (P z).val) ((m+l)*Fintype.card n) := by
  obtain ⟨R,r⟩ := neg
  refine ⟨_,_,det_lim r,.of_forall fun z => ?_⟩
  rw [← det_mul,Matrix.smul_mul,Matrix.mul_smul,Units.mul_inv,smul_smul,← pow_add,
    det_smul,det_one,mul_one,pow_mul]

theorem prepare (u : Axis t σ e) (κ : n → ℤ)
    (pos : ∃ m : ℕ, Ext (fun z => q z ^ m • (P z).val))
    (neg : ∃ l : ℕ, Ext (fun z => q z ^ l • ((P z)⁻¹).val)) :
    Prepared t σ e κ (fun z => (P z).val) := by
  obtain ⟨m,h⟩ := pos
  obtain ⟨l,k⟩ := neg
  obtain ⟨D,M,L,a,R,ha,det,g,r,s⟩ := saturate u κ h (Bound.power m k)
  refine ⟨(t^m) • D,M,m * Fintype.card n + L,a,R,ha,?_,g.smul _,r.congr ?_,s⟩
  · rw [det_smul,det,pow_add,pow_mul,_root_.mul_assoc]
  filter_upwards [u.time] with z hz
  have h : (t^m • D).map (e z) = q z ^ m • D.map (e z) := by
    ext i j
    simp [hz]
  simp only [change,h,Matrix.smul_mul,Matrix.mul_smul]

theorem prepare_orbit (u : Axis t σ e) (κ : n → ℤ)
    {B : ExponentialGauge n} (o : Orbit B P) :
    Prepared t σ e κ (fun z => (B.correct P z).val) :=
  prepare u κ o.mer_correct o.mer_inv

end JSP1045.Prym.Lattice
#print axioms JSP1045.Prym.Lattice.prepare_orbit
