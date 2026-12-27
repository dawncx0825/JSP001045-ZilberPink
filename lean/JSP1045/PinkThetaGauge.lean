import JSP1045.PinkThetaUnique

/-! Covariance of the quadratic trivialization on complex homology. -/
noncomputable section
namespace JSP1045.Jacobi
open Matrix OAI.NumberTheory.Transcendence MatrixAnalytic Exponential.Siegel
open scoped Matrix.Norms.Elementwise
variable {g : ℕ} {τ : Mat g}

def edge (z : V g) : Vect g := Sum.elim 0 z

lemma edge_proj (τ : Mat g) (z : V g) : W τ *ᵥ edge z = z := by
  simp [W_mulVec,edge]

lemma edge_quad (τ : Mat g) (z : V g) : thetaQuad τ (edge z) = 0 := by
  simp [thetaQuad,edge]

lemma edge_analytic (z : V g) : AnalyticAt ℂ edge z := by
  refine (analyticAt_pi_iff (f := fun i (y : V g) => edge y i)).mpr ?_
  rintro (i|i)
  · exact analyticAt_const
  · exact (analyticAt_id (z := z) (𝕜 := ℂ)).pi_apply i

def pairing (v w : Vect g) := v ⬝ᵥ J (Fin g) ℂ *ᵥ w
def signQ (v : Vect g) := fstV v ⬝ᵥ sndV v

lemma kernel_factor (h : IsSiegel τ) (v k : Vect g) (e : W τ *ᵥ k = 0) :
    thetaF 0 τ (v + k) = expi (pairing v k) * thetaF 0 τ v := by
  have b : sndV k = -(τ *ᵥ fstV k) := by
    rw [W_mulVec,add_comm] at e
    exact eq_neg_of_add_eq_zero_left e
  have ht := quad_transpose τ (fstV v) (fstV k)
  rw [h.1.eq] at ht
  simp only [thetaF,thetaQuad,mulVec_add,e,add_zero,← mul_assoc,← expi_add]
  congr 2
  simp only [fstV_add,add_dotProduct,pairing,pair_blocks,b,dotProduct_neg,sub_neg_eq_add,
    W_mulVec,dotProduct_add,← ht,dotProduct_comm (fstV k) (sndV v)]
  ring

def pull (τ : Mat g) (P : Gamma g) (z : V g) := thetaF 0 τ (P.mx ℂ *ᵥ edge z)

theorem gauge (h : IsSiegel τ) (P : Gamma g) (w : Vect g) :
    thetaF 0 τ (P.mx ℂ *ᵥ w) = expi (thetaQuad (P.act τ) w) *
      pull τ P (W (P.act τ) *ᵥ w) := by
  let z := W (P.act τ) *ᵥ w
  let k := w - edge z
  have ek : W τ *ᵥ (P.mx ℂ *ᵥ k) = 0 := by
    rw [mulVec_mulVec,P.W_act h,← mulVec_mulVec,show W (P.act τ) *ᵥ k = 0 by
      unfold k; rw [mulVec_sub,edge_proj]; exact sub_self _,mulVec_zero]
  have eq := kernel_factor h (P.mx ℂ *ᵥ edge z) _ ek
  rw [← mulVec_add,show edge z + k = w by unfold k; abel,pairing,Gamma.pair_mx] at eq
  have ep : edge z ⬝ᵥ J (Fin g) ℂ *ᵥ k = thetaQuad (P.act τ) w := by
    rw [pair_blocks,show fstV k = fstV w by
      change fstV w - fstV (edge z) = fstV w; simp [edge]]
    simp [thetaQuad,edge,z,dotProduct_comm]
  rw [ep] at eq
  exact eq

theorem pull_smooth (h : IsSiegel τ) (P : Gamma g) :
    ContDiff ℂ 1 (pull τ P) := by
  refine contDiff_iff_contDiffAt.mpr fun z => AnalyticAt.contDiffAt ?_
  have a : AnalyticAt ℂ (fun y => P.mx ℂ *ᵥ edge y) z :=
    analyticAt_const.matrix_mulVec (edge_analytic z)
  have f : AnalyticAt ℂ (fun y => fstV (P.mx ℂ *ᵥ edge y)) z :=
    (analyticAt_pi_iff (f := fun i (y : V g) => (P.mx ℂ *ᵥ edge y) (Sum.inl i))).mpr
      fun i => a.pi_apply (Sum.inl i)
  have w : AnalyticAt ℂ (fun y => W τ *ᵥ (P.mx ℂ *ᵥ edge y)) z :=
    analyticAt_const.matrix_mulVec a
  exact (analyticAt_const.mul (f.dotProduct w)).cexp.mul
    (analyticAt_θ analyticAt_const analyticAt_const analyticAt_const w h)

theorem pull_nonzero (h : IsSiegel τ) (P : Gamma g) : ∃ z, pull τ P z ≠ 0 := by
  obtain ⟨b,hb⟩ := h.exists_theta_nonzero_left_zero 0
  let z : V g := fun i => b i
  let w := P⁻¹.mx ℂ *ᵥ edge z
  have e := gauge h P w
  rw [show P.mx ℂ *ᵥ w = edge z by simp [w,mulVec_mulVec]] at e
  refine ⟨W (P.act τ) *ᵥ w,fun t => hb ?_⟩
  rw [t,mul_zero,thetaF,edge_quad,edge_proj,expi,mul_zero,Complex.exp_zero,one_mul,
    fstV_zero,sndV_zero] at e
  simpa only [θ,θterm,zero_add,add_zero] using e

end JSP1045.Jacobi
#print axioms JSP1045.Jacobi.gauge
#print axioms JSP1045.Jacobi.pull_smooth
#print axioms JSP1045.Jacobi.pull_nonzero
