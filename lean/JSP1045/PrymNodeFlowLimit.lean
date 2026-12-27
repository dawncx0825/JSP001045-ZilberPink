import JSP1045.PrymNodeFlow

/-! Evaluate on the fibre through a branch point without dividing
by the vanishing square root. -/
noncomputable section
set_option maxHeartbeats 300000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme Filter Topology Function
open OAI.NumberTheory.Transcendence LogFam LogSch Analytic
open Neck
local notation "D" => ℂ × ℂ
variable {S : Scheme.{0}} {Y : SFT S} {b : S.pt ℂ} {t : ℂ}
    {g : D → Y.X.pt ℂ} {z : D} {m : (omega Y).Raw}

lemma Vertical.estimate (a : Vertical Y g t b z) {y r s : Y.X.Raw}
    (hs : Y.X.RegAt (g z).support s)
    (eq : ∀ᶠ u in 𝓝[level t] z, y (g u).support • m (g u).support =
      r (g u).support • ((od Y).stalk (g u).support).dx (s (g u).support)) :
    ∀ᶠ u in 𝓝[level t] z, (g u).eval y * measureFlow Y g t b m u =
      (g u).eval r * deriv ((fun u => (g u).eval s) ∘ flow u) 0 := by
  have f := ((pt.continuous_support.tendsto _).comp a.2.1.continuousAt.tendsto).eventually
    (Scheme.RegAt.eventually hs)
  filter_upwards [a.nearby,eq,f.filter_mono nhdsWithin_le_nhds] with u au he h'
  exact au.value h' he

theorem Vertical.continuous (a : Vertical Y g t b z)
    (hm : (omega Y).RegAt (g z).support m)
    (sm : Y.π.SmoothAt (g z).support) (dim : Y.π.rdim (g z).support = 1) :
    ContinuousWithinAt (measureFlow Y g t b m) (level t) z := by
  obtain ⟨r,s,hr,hs,h⟩ := local_coefficient hm sm dim
  have t' := ((pt.continuous_support.tendsto _).comp a.2.1.continuousAt.tendsto).eventually h
  have k := a.estimate (m := m) (r := r) (y := 1) hs (by
    filter_upwards [t'.filter_mono nhdsWithin_le_nhds] with u hu
    rw [Pi.one_apply,one_smul]
    exact hu)
  have R : AnalyticAt ℂ (fun u => (g u).eval r) z := ((pt.regAt_eval hr).comp a.2.1).analyticAt
  have T : AnalyticAt ℂ (fun u => (g u).eval s) z := ((pt.regAt_eval hs).comp a.2.1).analyticAt
  apply (vertical_continuous R T).continuousWithinAt.congr_of_eventuallyEq_of_mem _ a.1
  filter_upwards [k] with u hu
  simpa only [map_one,one_mul] using hu

theorem Vertical.smooth (a : Vertical Y g t b z)
    (hm : (omega Y).RegAt (g z).support m)
    (sm : Y.π.SmoothAt (g z).support) (dim : Y.π.rdim (g z).support = 1)
    (nt : t ≠ 0) {y r s : Y.X.Raw} {k : D → ℂ}
    (hs : Y.X.RegAt (g z).support s)
    (eq : ∀ᶠ u in 𝓝[level t] z, y (g u).support • m (g u).support =
      r (g u).support • ((od Y).stalk (g u).support).dx (s (g u).support))
    (root : ∀ᶠ u in 𝓝 z, u.1-u.2 = k u * (g u).eval y)
    {R T : D → ℂ} (hr : ∀ᶠ u in 𝓝 z, R u = k u * (g u).eval r)
    (hd : ∀ᶠ u in 𝓝 z, T u = (g u).eval s)
    (r₁ : AnalyticAt ℂ R z) (t₁ : AnalyticAt ℂ T z)
    (r₂ : AnalyticAt ℂ R z.swap) (t₂ : AnalyticAt ℂ T z.swap)
    (er : ∀ᶠ w in 𝓝 z, R w.swap = R w) (es : ∀ᶠ w in 𝓝 z, T w.swap = T w) :
    measureFlow Y g t b m z = regular (coeff R T) z := by
  apply smooth_value nt a.1 r₁ t₁ r₂ t₂ er es (a.continuous hm sm dim)
  filter_upwards [a.estimate hs eq,root.filter_mono nhdsWithin_le_nhds,
    hr.filter_mono nhdsWithin_le_nhds,hd.eventually_nhds.filter_mono nhdsWithin_le_nhds,
    t₁.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with u hu hy hr' hd' ha
  have e : Tendsto (flow u) (𝓝 0) (𝓝 u) := by
    simpa only [flow_zero] using (flow_analytic u).continuousAt.tendsto
  have d : T ∘ flow u =ᶠ[𝓝 0] (fun w => (g w).eval s) ∘ flow u := e.eventually hd'
  rw [hy,hr',mul_assoc,hu,← flow_eval ha,d.deriv_eq,mul_assoc]

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.Vertical.smooth
