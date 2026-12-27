import JSP1045.SemiBound
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ComparisonDerivative
import OAI.AlgebraicGeometry.ZilberPink.AG.AffineEmbed

/-! A first-order error term with zero differential has arbitrarily
small local Lipschitz constant in ambient affine coordinates. -/
noncomputable section
namespace JSP1045.PanelGrowth

open Set _root_.Topology Filter Matrix
open scoped NNReal
open OAI.NumberTheory.Transcendence Geo
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Jacobi.GrowthData AG

variable {H : Hall}

set_option maxHeartbeats 550000 in
theorem remainder (s : H.Mark) (R : H.Mark → ℂ)
    (an : ∀ (g : (sensors H → ℂ) → H.Mark) (z), Glass g z → g z = s → AnalyticAt ℂ (R ∘ g) z)
    (der : ∀ g : Plot H, g.pt 0 = s → HasDerivAt (R ∘ g.pt) 0 0) :
    ∃ U ∈ 𝓝 s, ∀ a ∈ U, ∀ b ∈ U,
      ‖R b - R a‖ ≤ ‖bar H (H.loc b) - bar H (H.loc a)‖ := by
  obtain ⟨n,t,p,hp,ep⟩ := exists_portal s
  choose P hP using fun i => (morph_hall H (t i)).exists_poly (bar_ci H)
  let x := bar H (H.loc s)
  let f (z : sensors H → ℂ) (i) := MvPolynomial.eval z (P i)
  have af : AnalyticAt ℂ f x := by
    apply analyticAt_pi_iff.mpr
    intro i
    exact AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) (P i)
  have eq (a) : f (bar H (H.loc a)) = view t a := funext fun i => hP i _
  have gh : Glass (p ∘ f) x := hp.glass.comp_of_eq af (eq s)
  have eg : (p ∘ f) x = s := congrArg p (eq s) |>.trans ep
  have ar := an _ x gh eg
  have dz : fderiv ℂ (R ∘ (p ∘ f)) x = 0 := by
    ext1 v
    exact (gh.slice_deriv v (k := R) ar.differentiableAt).unique
      (der _ ((gh.slice_zero v).trans eg))
  obtain ⟨V,hV,hL⟩ := ar.hasStrictFDerivAt.exists_lipschitzOnWith_of_nnnorm_lt
    (K := 1) (by rw [dz]; simp)
  have hv := hp.target
  rw [ep] at hv
  have h : ∀ᶠ a in 𝓝 s, bar H (H.loc a) ∈ V ∧ (p ∘ f) (bar H (H.loc a)) = a := by
    filter_upwards [((bar_emb H).continuous.comp H.loc.continuous).continuousAt hV,hv] with a ha he
    exact ⟨ha,(congrArg p (eq a)).trans he⟩
  refine ⟨_,h,fun a ha b hb => ?_⟩
  have d := hL.dist_le_mul _ hb.1 _ ha.1
  have ea : p (f (bar H (H.loc a))) = a := ha.2
  have eb : p (f (bar H (H.loc b))) = b := hb.2
  simpa only [Function.comp_apply,ea,eb,NNReal.coe_one,one_mul,dist_eq_norm] using d

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.remainder
