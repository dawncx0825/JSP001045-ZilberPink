import JSP1045.PinkThetaIntegral
import OAI.NumberTheory.Transcendence.Exponential.Siegel.ThetaAnalytic

/-! The principal theta space has dimension at most one. -/
noncomputable section
namespace JSP1045.Jacobi
open Topology Filter Set MeasureTheory UnitAddTorus Matrix
open OAI.NumberTheory.Transcendence.Exponential.Siegel
open scoped Real Matrix.Norms.Elementwise
variable {g : ℕ} {τ : Mat g} {f h : V g → ℂ}

structure Law (τ : Mat g) (f : V g → ℂ) : Prop where
  smooth : ContDiff ℂ 1 f
  periodic : Periods f
  quasiperiodic (z : V g) (n : Fin g → ℤ) :
    θexp τ z (iv ℂ n) * f (z + τ *ᵥ iv ℂ n) = f z

theorem character_eval (n : Fin g → ℤ) (a : Fin g → ℝ) :
    mFourier n (wrap a) = Complex.exp (2 * π * Complex.I * (iv ℂ n ⬝ᵥ rc a)) := by
  simp only [mFourier,ContinuousMap.coe_mk,wrap,fourier_coe_apply,Complex.ofReal_one,div_one,
    dotProduct,iv,rc,Finset.mul_sum,Complex.exp_sum,mul_assoc]

theorem Law.coeff (p : Law τ f) (z : V g) (n : Fin g → ℤ) :
    mFourierCoeff (lift f z) n = θexp τ z (iv ℂ n) * mean f 0 := by
  rw [p.periodic.const p.smooth 0 (z + τ *ᵥ iv ℂ n),mean,← integral_const_mul]
  unfold mFourierCoeff
  congr 1
  · change Measure.pi (fun _ : Fin g => (AddCircle.haarAddCircle : Measure UnitAddCircle)) =
      Measure.pi (fun _ : Fin g => (volume : Measure UnitAddCircle))
    simp [AddCircle.volume_eq_smul_haarAddCircle]
  funext x
  obtain ⟨a,rfl⟩ := open_wrap.surjective x
  rw [smul_eq_mul,character_eval,p.periodic.eval,p.periodic.eval,
    show z + τ *ᵥ iv ℂ n + rc a = z + rc a + τ *ᵥ iv ℂ n by abel]
  conv_lhs => rw [← p.quasiperiodic (z + rc a) n,θexp_add_z]
  rw [show iv ℂ (-n) = -iv ℂ n by ext; simp [iv],neg_dotProduct,mul_neg,
    Complex.exp_neg,← mul_assoc,← mul_assoc,inv_mul_cancel₀ (Complex.exp_ne_zero _),one_mul]

theorem Law.zero (p : Law τ f) (hm : mean f 0 = 0) (z : V g) : f z = 0 := by
  let F : C(U g,ℂ) := ⟨lift f z,p.periodic.cont p.smooth.continuous z⟩
  have e : mFourierCoeff F = 0 := by
    funext n
    exact (p.coeff z n).trans (by rw [hm,mul_zero]; rfl)
  have hs : Summable (mFourierCoeff F) := by rw [e]; exact summable_zero
  have s := hasSum_mFourier_series_apply_of_summable hs (wrap 0)
  rw [e] at s
  simp only [Pi.zero_apply, zero_smul] at s
  have u : lift f z (wrap 0) = 0 := s.unique hasSum_zero
  simpa [p.periodic.eval,show rc (0 : Fin g → ℝ) = 0 by ext; simp [rc]] using u

theorem Law.proportional (p : Law τ f) (q : Law τ h) (hf : ∃ z, f z ≠ 0) (hh : ∃ z, h z ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z, f z = c * h z := by
  obtain ⟨x,hx⟩ := hf
  obtain ⟨y,hy⟩ := hh
  have mf : mean f 0 ≠ 0 := fun e => hx (p.zero e x)
  have mh : mean h 0 ≠ 0 := fun e => hy (q.zero e y)
  let c := mean f 0 / mean h 0
  let u := fun z => f z - c * h z
  have pu : Law τ u := by
    refine ⟨p.smooth.sub (contDiff_const.mul q.smooth),fun z v => ?_,fun z n => ?_⟩
    · simp only [u,p.periodic z v,q.periodic z v]
    · simp only [u,mul_sub,p.quasiperiodic,mul_left_comm _ c,q.quasiperiodic]
  have mu : mean u 0 = 0 := by
    change (∫ x, lift f 0 x - c * lift h 0 x) = 0
    rw [integral_sub ((p.periodic.cont p.smooth.continuous 0).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
      (((q.periodic.cont q.smooth.continuous 0).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _),integral_const_mul]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ mh).symm
  exact ⟨c,div_ne_zero mf mh,fun z => sub_eq_zero.mp (pu.zero mu z)⟩

end JSP1045.Jacobi
#print axioms JSP1045.Jacobi.Law.proportional
