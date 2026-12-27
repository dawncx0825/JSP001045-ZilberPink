import JSP1045.PinkThetaHarnack
import JSP1045.PinkThetaDet
import OAI.NumberTheory.Transcendence.Exponential.Siegel.Action

noncomputable section
namespace JSP1045.Jacobi
open Matrix OAI.NumberTheory.Transcendence.Exponential.Siegel
open scoped Matrix.Norms.Elementwise
variable {g : ℕ} {τ : ℂ → Mat g}

structure SiegelRay (τ : ℂ → Mat g) : Prop where
  siegel : ∀ z : ℂ, -1 < z.re → IsSiegel (τ z)
  hol : ∀ z : ℂ, -1 < z.re → ∀ i j, DifferentiableAt ℂ (fun w => τ w i j) z

lemma SiegelRay.quad (h : SiegelRay τ) {z : ℂ} (hz : 0 ≤ z.re) (v : Fin g → ℝ) :
    v ⬝ᵥ Y (τ 1) *ᵥ v ≤ ‖z+3‖^2 * (v ⬝ᵥ Y (τ z) *ᵥ v) := by
  by_cases hv : v = 0
  · simp [hv]
  let f (w : ℂ) := (Complex.ofReal ∘ v) ⬝ᵥ τ w *ᵥ (Complex.ofReal ∘ v)
  have eq (w) : (f w).im = v ⬝ᵥ Y (τ w) *ᵥ v := by
    simp [f,dotProduct,mulVec,Y_apply]
  have df (w : ℂ) (hw : -1 < w.re) : DifferentiableAt ℂ f w := by
    simp only [f,dotProduct,mulVec]
    exact DifferentiableAt.fun_sum fun i _ => differentiableAt_const _ |>.mul
      (DifferentiableAt.fun_sum fun j _ => (h.hol w hw i j).mul_const _)
  have p (w : ℂ) (hw : -1 < w.re) : 0 < (f w).im := by
    rw [eq]; simpa using (h.siegel w hw).2.dotProduct_mulVec_pos hv
  simpa only [eq] using harnack df p hz

theorem SiegelRay.height (h : SiegelRay τ) {z : ℂ} (hz : 0 ≤ z.re) :
    ht (τ 1) ≤ (‖z+3‖^2)^g * ht (τ z) := by
  have s := h.siegel 1 (by norm_num)
  have k := h.siegel z (by linarith)
  have p : ((‖z+3‖^2 : ℝ) • Y (τ z) - Y (τ 1)).PosSemidef := by
    refine posSemidef_iff_dotProduct_mulVec.mpr
      ⟨(k.2.isHermitian.smul (by simp [IsSelfAdjoint])).sub s.2.isHermitian, fun v => ?_⟩
    rw [sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,sub_nonneg]
    simpa using h.quad hz v
  simpa [ht,det_smul] using det_mono_pos s.2 p

end JSP1045.Jacobi
#print axioms JSP1045.Jacobi.SiegelRay.height
