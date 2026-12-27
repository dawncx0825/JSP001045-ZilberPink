import JSP1045.GenericJet

/-! Local analytic sections at all generic points of a root chart. -/
noncomputable section
namespace JSP1045
open Set Module Filter Topology
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
open OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

theorem analytic_right {E B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] {f : E → B} {x : E}
    (hf : AnalyticAt ℂ f x) (sur : Function.Surjective (fderiv ℂ f x)) :
    ∃ g : B → E, AnalyticAt ℂ g (f x) ∧ g (f x) = x ∧ ∀ᶠ y in 𝓝 (f x), f (g y) = y := by
  have d := (fderiv ℂ f x).toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top] at d
  obtain ⟨e,hx,pr,_,hs⟩ := AnalyticSard.chart (fderiv ℂ f x).ker hf sur d.symm
  let j := fun y : B => (y,(e x).2)
  have aj : AnalyticAt ℂ j (f x) := analyticAt_id.prod analyticAt_const
  have eq : j (f x) = e x := Prod.ext (pr x).symm rfl
  refine ⟨e.symm ∘ j, (show AnalyticAt ℂ e.symm (j (f x)) by rw [eq]; exact hs).comp aj,
    by rw [Function.comp_apply,eq,e.left_inv hx],?_⟩
  have h : e.target ∈ 𝓝 (j (f x)) := eq.symm ▸ e.open_target.mem_nhds (e.map_source hx)
  filter_upwards [aj.continuousAt.preimage_mem_nhds h] with y hy
  rw [Function.comp_apply,← pr,e.right_inv hy]

variable {I J : Type} [Fintype I] [Fintype J]

theorem stem_split {r : Root J} {x : J → ℂ} (hx : x ∈ r.base)
    (b : (J → ℂ) →L[ℂ] (I → ℂ)) (ι : I → J)
    (proj : ∀ y i, b y i = y (ι i)) (gt : GenericPoint univ (b x)) :
    SplitAt b (r.hull x) x := by
  obtain ⟨g,h⟩ := r.exists_stem hx
  obtain ⟨s,hs,eq,inv⟩ := analytic_right ((b.analyticAt _).comp h.analytic)
    (stem_surj h b ι proj gt)
  rw [Function.comp_apply,h.center] at hs eq inv
  have ts : Tendsto s (𝓝 (b x)) (𝓝 (r.param x)) := eq ▸ hs.continuousAt.tendsto
  refine ⟨g ∘ s,(show AnalyticAt ℂ g (s (b x)) by rw [eq]; exact h.analytic).comp hs,
    by rw [Function.comp_apply,eq,h.center],?_⟩
  exact ((h.tendsto.comp ts).eventually (r.hull_germ hx)).and inv

end JSP1045
