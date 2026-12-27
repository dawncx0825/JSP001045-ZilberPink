import JSP1045.PinkThetaGrid

noncomputable section
namespace JSP1045.Jacobi
open Matrix OAI.NumberTheory.Transcendence Exponential.Siegel ThetaSpace
open scoped Matrix.Norms.Elementwise
variable {g : ℕ} {τ : Mat g} [BasisBounds.{0}] (G : Grid g)

lemma detect_z_reduced (h : Reduced τ) (z v : V g) (s : ℂ)
    (e : ∀ b : Sample g G.N,
      fderiv ℂ (θχ (sam b) τ) z v = s * θχ (sam b) τ z) : v = 0 := by
  apply congrArg Prod.snd (detect_pair G h z (0,v) (show (0 : Mat g).IsSymm from rfl) s ?_)
  intro b
  have a := (h.siegel.analyticAt_θχ_uncurry (sam b) z).differentiableAt.hasFDerivAt.comp
    (f := fun y => (τ,y)) z ((hasFDerivAt_const τ z).prodMk (hasFDerivAt_id (𝕜 := ℂ) z))
  have k : fderiv ℂ (θχ (sam b) τ) z v =
      fderiv ℂ (Function.uncurry (θχ (sam b))) (τ,z) (0,v) :=
    DFunLike.congr_fun a.fderiv v
  rw [← k,e]

lemma move_jet {f F a : V g → ℂ} {c s : ℂ} {z v : V g} (L : V g →L[ℂ] V g)
    (da : DifferentiableAt ℂ a z) (df : DifferentiableAt ℂ f (L z))
    (dF : DifferentiableAt ℂ F z) (ha : a z ≠ 0) (hc : c ≠ 0)
    (e : ∀ w, a w * f (L w) = c * F w) (d : fderiv ℂ f (L z) (L v) = s * f (L z)) :
    fderiv ℂ F z v = (s + fderiv ℂ a z v / a z) * F z := by
  have q : a * (f ∘ L) = fun w => c * F w := funext e
  have t := congrArg (fun k => fderiv ℂ k z v) q
  rw [fderiv_mul da (df.comp z L.differentiableAt),fderiv_comp z df L.differentiableAt,
    L.fderiv,fderiv_const_mul dF] at t
  change a z * fderiv ℂ f (L z) (L v) + f (L z) * fderiv ℂ a z v = c * fderiv ℂ F z v at t
  rw [d] at t
  apply (mul_right_inj' hc).mp
  rw [← t,mul_left_comm c,← e z]
  field_simp

theorem grid_detect (h : IsSiegel τ) (z v : V g) (s : ℂ)
    (e : ∀ i : G.I, fderiv ℂ (θχ i.val τ) z v = s * θχ i.val τ z) : v = 0 := by
  obtain ⟨P,r,hr⟩ := h.reduce
  obtain ⟨w,rfl⟩ := denom_surj h P z
  obtain ⟨u,rfl⟩ := denom_surj h P v
  let L := (P.denom τ).mulVecLin.toContinuousLinearMap
  suffices u = 0 by rw [this,mulVec_zero]
  apply detect_z_reduced G hr w u (s + fderiv ℂ (twist τ P) w u / twist τ P w)
  intro b
  obtain ⟨i,c,hc,k⟩ := sample G h r b
  exact move_jet L (twist_an τ P w).differentiableAt
    (h.analyticAt_θχ_z i.val (L w)).differentiableAt
    (hr.siegel.analyticAt_θχ_z (sam b) w).differentiableAt
    (twist_ne τ P w) hc k (e i)

end JSP1045.Jacobi
#print axioms JSP1045.Jacobi.grid_detect
