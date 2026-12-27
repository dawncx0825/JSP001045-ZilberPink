import JSP1045.PinkThetaGauge
import JSP1045.PinkThetaTransport

noncomputable section
namespace JSP1045.Jacobi
open Matrix OAI.NumberTheory.Transcendence MatrixAnalytic Exponential.Siegel ThetaSpace
open scoped Matrix.Norms.Elementwise
variable {g : ℕ} {τ : Mat g} {P : Gamma g} [BasisBounds.{0}] (G : Grid g)

def twist (τ : Mat g) (P : Gamma g) (z : V g) :=
  expi (thetaQuad τ (P.mx ℂ *ᵥ edge z))

lemma twist_ne (τ : Mat g) (P : Gamma g) (z : V g) : twist τ P z ≠ 0 :=
  Complex.exp_ne_zero _

lemma twist_an (τ : Mat g) (P : Gamma g) (z : V g) : AnalyticAt ℂ (twist τ P) z := by
  have a : AnalyticAt ℂ (fun y => P.mx ℂ *ᵥ edge y) z :=
    analyticAt_const.matrix_mulVec (edge_analytic z)
  have f : AnalyticAt ℂ (fun y => fstV (P.mx ℂ *ᵥ edge y)) z :=
    (analyticAt_pi_iff (f := fun i (y : V g) => (P.mx ℂ *ᵥ edge y) (Sum.inl i))).mpr
      fun i => a.pi_apply (Sum.inl i)
  exact (analyticAt_const.mul (f.dotProduct (analyticAt_const.matrix_mulVec a))).cexp

lemma sample (h : IsSiegel τ) (r : Good τ P) (b : Sample g G.N) :
    ∃ i : G.I, ∃ c : ℂ, c ≠ 0 ∧ ∀ z : V g,
      twist τ P z * θχ i.val τ (P.denom τ *ᵥ z) = c * θχ (sam b) (P.act τ) z := by
  obtain ⟨i,c,hc,e⟩ := back_sample G h r (up G.small_dvd (level_sam G.small_ne b))
  refine ⟨i,c,hc,fun z => ?_⟩
  have k := e (edge z)
  rw [thetaF_vec,thetaF_vec,mulVec_mulVec,P.W_act h,← mulVec_mulVec,edge_proj,
    edge_quad,show expi 0 = 1 by simp [expi],one_mul] at k
  exact k

lemma denom_surj (h : IsSiegel τ) (P : Gamma g) : Function.Surjective (mulVec (P.denom τ)) :=
  fun v => ⟨(P.denom τ)⁻¹ *ᵥ v, by
    rw [mulVec_mulVec,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (P.denom_unit h)),one_mulVec]⟩

theorem grid_nonzero (h : IsSiegel τ) (z : V g) :
    ∃ i : G.I, θχ i.val τ z ≠ 0 := by
  obtain ⟨P,r,hr⟩ := h.reduce
  obtain ⟨w,rfl⟩ := denom_surj h P z
  obtain ⟨b,hb⟩ := readable.large G.read (reduced_control hr) w
  obtain ⟨i,c,hc,e⟩ := sample G h r b
  refine ⟨i,fun he => ?_⟩
  have t := e w
  rw [he,mul_zero,eq_comm,mul_eq_zero,or_iff_right hc] at t
  unfold sam at t
  rw [t,norm_zero] at hb
  norm_num at hb

end JSP1045.Jacobi
#print axioms JSP1045.Jacobi.grid_nonzero
