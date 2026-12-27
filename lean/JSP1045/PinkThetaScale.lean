import JSP1045.PinkThetaSiegelRay
import JSP1045.PinkGrowthRay

/-! A scalar normalization for real homology evaluations. Its absolute
value is invariant after accounting for the theta multiplier, and the
holomorphic substitute is uniformly controlled on every boundary line. -/
noncomputable section
namespace JSP1045.Jacobi
open Matrix OAI.NumberTheory.Transcendence.Exponential.Siegel JSP1045.PinkGrowth
open scoped Matrix.Norms.Elementwise
variable {g : ℕ} {τ σ : Mat g}

def scale (τ : Mat g) := Real.sqrt (Real.sqrt (ht τ))
lemma scale_pos (h : IsSiegel τ) : 0 < scale τ :=
  Real.sqrt_pos.mpr (Real.sqrt_pos.mpr h.ht_pos)
lemma scale_four (h : IsSiegel τ) : scale τ ^ 4 = ht τ := by
  rw [show 4 = 2*2 by rfl,pow_mul,scale,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt h.ht_pos.le]

lemma scale_mul (h : IsSiegel τ) (k : IsSiegel σ) {c : ℂ}
    (e : ht σ = ‖c‖ ^ 4 * ht τ) : scale σ = ‖c‖ * scale τ := by
  apply (pow_left_inj₀ (scale_pos k).le (mul_nonneg (norm_nonneg _) (scale_pos h).le) (by decide : 4 ≠ 0)).mp
  rw [mul_pow,scale_four h,scale_four k,e]

def shade (g : ℕ) (z : ℂ) := ((4 : ℂ)/(z+3))^g

lemma big {z : ℂ} (hz : 0 ≤ z.re) : 1 ≤ ‖z+3‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  simp; linarith

lemma shade_slow (g : ℕ) : Slow (shade g) := by
  have e : Slow (fun z : ℂ => 4/(z+3)) := by
    refine ⟨fun z hz => ?_,4,by norm_num,0,fun z hz => ?_⟩
    · have n := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (big hz))
      fun_prop (disch := assumption)
    · rw [norm_div,pow_zero,mul_one]
      norm_num
      exact div_le_self (by norm_num) (big hz)
  exact e.pow g

lemma shade_one (g : ℕ) : shade g 1 = 1 := by norm_num [shade,show (1:ℂ)+3=4 by norm_num]

theorem shade_scale {f : ℂ → Mat g} (h : SiegelRay f) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖shade g z‖ * scale (f 1) ≤ 4^g * scale (f z) := by
  have p := h.siegel 1 (by norm_num)
  have q := h.siegel z (by linarith)
  have l : scale (f 1) ≤ ‖z+3‖^g * scale (f z) := by
    apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by have := scale_pos q; positivity)
    rw [mul_pow,scale_four p,scale_four q]
    refine (h.height hz).trans (mul_le_mul_of_nonneg_right ?_ q.ht_pos.le)
    rw [← pow_mul,← pow_mul]
    exact pow_le_pow_right₀ (big hz) (by omega)
  rw [shade,norm_pow,norm_div,div_pow,div_mul_eq_mul_div,
    div_le_iff₀ (pow_pos (zero_lt_one.trans_le (big hz)) _)]
  norm_num
  rw [mul_assoc,mul_comm (scale (f z))]
  exact mul_le_mul_of_nonneg_left l (by positivity)

end JSP1045.Jacobi
#print axioms JSP1045.Jacobi.shade_scale
