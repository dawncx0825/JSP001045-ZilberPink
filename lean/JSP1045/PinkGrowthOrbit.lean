import JSP1045.PinkGrowthAffine
import OAI.AlgebraicGeometry.ZilberPink.Pink.ComplexCharts

/-! A polynomially parametrized complex orbit represents a real half-plane
in the domain. The factorization is the one for the affine group of the
line, obtained inside the ambient algebraic group. -/
noncomputable section
namespace JSP1045.PinkGrowth
open OAI.AlgebraicGeometry.ZilberPink.Pink
open OAI.NumberTheory.Transcendence Groups Matrix Analytic Filter Topology
open QGrp Hodge PointedDomain
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped OAI.NumberTheory.Transcendence.PeriodRelations.ZetaDeterminant
open scoped RealApproximation Matrix.Norms.Operator Satin Plot

variable {G : QGrp} {H E : G.lie}

theorem factor_ex (h : ⁅H,E⁆ = E) (z : ℂ) :
    G.ex (z • H) = G.ex ((Complex.I * (Complex.exp z - 1)) • E) *
      G.ex (z • (H - Complex.I • E)) := by
  rw [← shift_ad h,← map_smul,G.ex_ad]
  have r : G.ex (z • H) * (G.ex (Complex.I • E))⁻¹ =
      G.ex ((-Complex.I * Complex.exp z) • E) * G.ex (z • H) := by
    apply (mul_inv_eq_iff_eq_mul).mp
    rw [← G.ex_neg,← G.ex_ad,← neg_smul,map_smul,dilate_ad h,smul_smul]
  rw [mul_assoc (G.ex (Complex.I • E)),r,← mul_assoc,← mul_assoc,
    ← G.ex_add_scalar,← G.ex_add_scalar,
    show Complex.I * (Complex.exp z - 1) + Complex.I + -Complex.I * Complex.exp z = 0 by ring,
    zero_smul,G.ex_zero,one_mul]

def realWord (H E : G.lie) (z : ℂ) : G :=
  G.ex ((-z.im / 2) • E) * G.ex (Real.log ((1 + z.re)/2) • H)

def axisCoeff (z : ℂ) := Complex.I * (z - 1) / 2

lemma word_equation (h : ⁅H,E⁆ = E) {z : ℂ} (hz : -1 < z.re) :
    realWord H E z = G.ex (axisCoeff z • E) *
      G.ex (((Real.log ((1 + z.re)/2) : ℝ) : ℂ) • (H - Complex.I • E)) := by
  rw [realWord,← Complex.coe_smul,← Complex.coe_smul,factor_ex h,← Complex.ofReal_exp,
    Real.exp_log (by linarith : 0 < (1 + z.re)/2),← mul_assoc,← G.ex_add_scalar]
  have e : ((-z.im / 2 : ℝ) : ℂ) + Complex.I * (((1 + z.re)/2 : ℝ) - (1:ℂ)) = axisCoeff z := by
    apply Complex.ext <;> simp [axisCoeff] <;> ring
  rw [e]

variable {m : PointedDomain}

def realFlow {X : m.P.lie} (h : X ∈ m.D.V) (t : ℝ) : m.moves :=
  ⟨_,m.steam.ex (m.D.V.smul_mem t h)⟩

lemma realFlow_cont {X : m.P.lie} (h : X ∈ m.D.V) : Continuous (realFlow h) :=
  (m.P.continuous_ex.comp (continuous_id.smul continuous_const)).subtype_mk _

def realLift {H E : m.P.lie} (hH : H ∈ m.D.V) (hE : E ∈ m.D.V) (g : m.moves)
    (z : ℂ) : m.moves :=
  g * (realFlow hE (-z.im / 2) * realFlow hH (Real.log ((1 + z.re)/2)))

theorem realLift_hol_open {H E : m.P.lie} (hH : H ∈ m.D.V) (hE : E ∈ m.D.V)
    (h : ⁅H,E⁆ = E) (x : m.dom) (day : H - Complex.I • E ∈ (m.h x).day) (g : m.moves)
    (z : ℂ) (hz : -1 < z.re) : HolAt (fun w => realLift hH hE g w • x) z := by
  have c : ∀ᶠ w : ℂ in 𝓝 z, -1 < w.re :=
    Complex.continuous_re.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (by linarith))
  have j : HolAt (fun w => g.val * m.P.ex (axisCoeff w • E)) z := by
    have k : HolAt (fun w => axisCoeff w • E) z := by
      apply regAt_subtype.mpr
      apply OAI.NumberTheory.Transcendence.PeriodRelations.ZetaDeterminant.regAt_matrix.mpr
      intro i j
      change HolAt (fun w => axisCoeff w * E.val i j) z
      apply holAt_of_analyticAt
      unfold axisCoeff
      fun_prop
    exact QGrp.regAt_mul regAt_const ((m.P.hol_ex _).comp k)
  refine PointedDomain.hol_in ?_ j x ?_
  · filter_upwards [c] with w hw
    have t : ContinuousAt (realLift hH hE g) w := by
      unfold realLift
      exact continuousAt_const.mul (((realFlow_cont hE).continuousAt.comp
        (Complex.continuous_im.continuousAt.neg.div_const _)).mul
        ((realFlow_cont hH).continuousAt.comp ((continuousAt_const.add
          Complex.continuous_re.continuousAt).div_const _ |>.log (by change (1 + w.re) / 2 ≠ 0; linarith))))
    have := m.continuous_act
    exact t.smul continuousAt_const
  · filter_upwards [c] with w hw
    have a := PointedDomain.align_act x (realLift hH hE g w).property
    let q := ((Real.log ((1+w.re)/2) : ℝ) : ℂ)
    have b := ((m.h x).mem_dawn _).mp ((m.h x).ex_dawn ((m.h x).day.smul_mem q day))
    have ab := a.mul b.inv
    change Align (g.val * realWord H E w * _) _ _ at ab
    rw [word_equation h hw,← mul_assoc,mul_inv_cancel_right] at ab
    exact ab

theorem realLift_hol {H E : m.P.lie} (hH : H ∈ m.D.V) (hE : E ∈ m.D.V)
    (h : ⁅H,E⁆ = E) (x : m.dom) (day : H - Complex.I • E ∈ (m.h x).day) (g : m.moves)
    (z : ℂ) (hz : 0 ≤ z.re) : HolAt (fun w => realLift hH hE g w • x) z :=
  realLift_hol_open hH hE h x day g z (by linarith)

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.realLift_hol_open
#print axioms JSP1045.PinkGrowth.realLift_hol
