import JSP1045.PinkGrowthOrbit
import JSP1045.PinkGrowthLog
import JSP1045.PinkGrowthMatrix
import JSP1045.PinkPureSeries

/-! Matrix normalization and polynomial growth on an affine half-plane.
The normalization depends only on a bounded pair of infinitesimal generators. -/
noncomputable section
namespace JSP1045.PinkGrowth
open OAI.AlgebraicGeometry.ZilberPink Pink PurePeriod
open OAI.NumberTheory.Transcendence Groups Matrix NormedSpace
open QGrp Hodge PointedDomain
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Matrix.Norms.Operator

variable {m : PointedDomain} {H E : m.P.lie} (hH : H ∈ m.D.V) (hE : E ∈ m.D.V)
  (g : m.moves) (h : ⁅H,E⁆ = E)

lemma realLift_one : realLift hH hE g 1 = g := by
  apply Subtype.ext
  change g.val * realWord H E 1 = g.val
  norm_num [realWord,m.P.ex_zero]

include h in
theorem realLift_poly (l : m.PureDomainData) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ n : ℕ, ∀ z : ℂ, 0 ≤ z.re →
    l.directStage.size (realLift hH hE g z) ≤ C * (1 + ‖z‖)^n := by
  have : Nonempty m.P.n := l.nonempty
  have e : Soft ⊤ budget (fun z => m.P.mat (realWord H E z.val)) := by
    have a := (soft_nil (-E.val) (nil_of_unit h).neg).matmul (soft_log H.val)
    exact a.congr (.of_forall fun z => by
      dsimp only [realWord]
      rw [m.P.mat_mul,neg_div,neg_smul,smul_neg]
      rfl)
  have i : Soft ⊤ budget (fun z => m.P.mat (realWord H E z.val)⁻¹) := by
    have a := (soft_log (-H.val)).matmul (soft_nil E.val (nil_of_unit h))
    exact a.congr (.of_forall fun z => by
      dsimp only [realWord]
      rw [_root_.mul_inv_rev,← m.P.ex_neg,← m.P.ex_neg,m.P.mat_mul,neg_div,
        neg_smul,neg_neg,smul_neg]
      rfl)
  have a : Soft ⊤ budget (fun z => l.directStage.size (realLift hH hE g z.val)) := by
    refine (((Soft.const (2 : ℝ)).add ((Soft.const (m.P.mat g.val)).matmul e).norm).add
      (i.matmul (Soft.const (m.P.mat g.val⁻¹))).norm).congr (.of_forall fun z => ?_)
    change 2 + ‖_‖ + ‖_‖ = 2 + ‖m.P.mat (g.val * realWord H E z.val)‖ +
      ‖m.P.mat (g.val * realWord H E z.val)⁻¹‖
    rw [_root_.mul_inv_rev,m.P.mat_mul,m.P.mat_mul]
  obtain ⟨n,hn⟩ := (Soft.top_iff budget_lb).mp a
  refine ⟨2^n,by positivity,n,fun z hz => (Real.le_norm_self _).trans ((hn ⟨z,hz⟩).trans ?_)⟩
  rw [← mul_pow]
  exact pow_le_pow_left₀ (zero_le_two.trans (budget_lb _))
    (show 2 + ‖z‖ ≤ 2 * (1 + ‖z‖) by linarith [norm_nonneg z]) _

def back (H E : m.P.lie) (g : m.moves) (z : ℂ) : m.P.Mat :=
  m.P.mat (m.P.ex (Real.log 2 • H)) *
    m.P.mat (m.P.ex ((-Complex.I * z / 2) • E)) * m.P.mat g.val⁻¹

include h in
lemma regular_back : Regular (back H E g) := by
  have r : Regular (fun z : ℂ => -Complex.I * z / 2) := by
    simp only [div_eq_mul_inv]
    fun_prop
  exact (regular_const.mul ((regular_orbit h).comp r)).mul regular_const

lemma back_imag (t : ℝ) :
    back H E g (t * Complex.I) = m.movesMat (realLift hH hE g (t * Complex.I))⁻¹ := by
  change _ = m.P.mat (g.val * realWord H E (t * Complex.I))⁻¹
  rw [back,realWord,_root_.mul_inv_rev,_root_.mul_inv_rev,← m.P.ex_neg,← m.P.ex_neg,
    m.P.mat_mul,m.P.mat_mul,Complex.mul_I_re,Complex.mul_I_im,Complex.ofReal_im,
    Complex.ofReal_re,neg_zero,add_zero,one_div,Real.log_inv,neg_smul,neg_neg,neg_div,
    neg_smul,neg_neg,neg_mul,mul_comm Complex.I,mul_assoc (t : ℂ),Complex.I_mul_I,mul_neg_one,neg_neg,
    show (t:ℂ)/2 = ((t/2:ℝ) : ℂ) by push_cast; rfl,Complex.coe_smul]

def adjust {G : QGrp} (H E : G.lie) : G.Mat :=
  G.mat (G.ex ((Complex.I / 2) • E)) * G.mat (G.ex (-Real.log 2 • H))

lemma adjust_normal : adjust H E * back H E g 1 * m.movesMat g = 1 := by
  change _ * _ * m.P.mat g.val = _
  rw [adjust,back,mul_one,neg_div,neg_smul,neg_smul,m.P.ex_neg,m.P.ex_neg,
    ← m.P.mat_mul,← m.P.mat_mul,← m.P.mat_mul,← m.P.mat_mul,← m.P.mat_mul]
  simp [mul_assoc,m.P.mat_one]

lemma adjust_bound {G : QGrp} [Nonempty G.n] {H E : G.lie} {C : ℝ}
    (a : ‖H.val‖ ≤ C) (b : ‖E.val‖ ≤ C) :
    ‖adjust H E‖ ≤ Real.exp (‖Complex.I / 2‖ * C) * Real.exp (‖-Real.log 2‖ * C) := by
  apply (norm_mul_le ..).trans
  apply mul_le_mul _ _ (norm_nonneg _) (Real.exp_pos _).le
  · refine (exp_estimate ((Complex.I / 2) • E.val)).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left b (norm_nonneg _)
  · refine (exp_estimate (-Real.log 2 • H.val)).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left a (norm_nonneg _)

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.realLift_poly
#print axioms JSP1045.PinkGrowth.adjust_normal
