import JSP1045.PinkThetaCost
import JSP1045.PinkThetaScale

/-! Polynomial growth of real theta values on a lifted half-plane. -/
noncomputable section
namespace JSP1045.Jacobi
open Matrix OAI.NumberTheory.Transcendence.Exponential.Siegel ThetaSpace JSP1045.PinkGrowth
open scoped Matrix.Norms.Elementwise
variable {g : ℕ} {f : ℂ → Mat g}

theorem SiegelRay.control (h : SiegelRay f) : ∃ K : ℝ, 0 < K ∧
    ∀ z : ℂ, 0 ≤ z.re → Control (K * (1+‖z‖)^2) (f z) := by
  obtain ⟨T,p,m⟩ := (h.siegel 1 (by norm_num)).eventually_lower
  let R := max 1 T⁻¹
  have b : 1 ≤ R := le_max_left _ _
  have l : 0 < R := zero_lt_one.trans_le b
  refine ⟨R * 3^2,by positivity,fun z hz => ?_⟩
  have d : ‖z+3‖ ≤ 3 * (1+‖z‖) := by
    apply (norm_add_le ..).trans
    norm_num; linarith [norm_nonneg z]
  refine ⟨h.siegel z (by linarith),?_,fun v => ?_⟩
  · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le b (by norm_num))
      (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg z)))
  calc
    v ⬝ᵥ v ≤ T⁻¹ * qv (Y (f 1)) v := (le_inv_mul_iff₀ p).mpr (m.self_of_nhds v)
    _ ≤ R * qv (Y (f 1)) v := mul_le_mul_of_nonneg_right (le_max_right ..)
      (qvY_nonneg (h.siegel _ (by norm_num)) _)
    _ ≤ R * (‖z+3‖^2 * qv (Y (f z)) v) := mul_le_mul_of_nonneg_left (h.quad hz v) l.le
    _ ≤ R * ((3 * (1+‖z‖))^2 * qv (Y (f z)) v) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) d _)
        (qvY_nonneg (h.siegel z (by linarith)) _)) l.le
    _ = _ := by ring

theorem SiegelRay.slow (h : SiegelRay f) (u : TChar g) {w : Vect g}
    (hw : ∃ v : Idx g → ℝ, w = Complex.ofReal ∘ v)
    (d : ∀ z : ℂ, 0 ≤ z.re → DifferentiableAt ℂ (fun t => thetaF u.vec (f t) w) z) :
    Slow (fun t => thetaF u.vec (f t) w) := by
  obtain ⟨v,rfl⟩ := hw
  obtain ⟨K,k,r⟩ := h.control
  refine ⟨d,K^g * expense u v,mul_nonneg (by positivity) (expense_nonneg ..),2*g,fun z hz => ?_⟩
  apply (real_theta_bound (r z hz) u v).trans
  rw [mul_pow,pow_mul]; exact le_of_eq (mul_right_comm ..)

end JSP1045.Jacobi
#print axioms JSP1045.Jacobi.SiegelRay.slow
