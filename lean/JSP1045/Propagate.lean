import JSP1045.MotionDensity
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Rank
import OAI.Analysis.AnalyticRank

/-! Propagate vanishing on a dense family of fiber germs by the analytic
constant rank theorem. The germ radii need not be bounded below. -/
noncomputable section
namespace JSP1045
open Filter Topology Module Set
open OAI.NumberTheory.Transcendence.Analytic
open OAI.AlgebraicGeometry.ZilberPink.AG

variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
variable {a : ι → ℂ} {b : (ι → ℂ) → B} {f : (ι → ℂ) → κ → ℂ} {Z : Set (κ → ℂ)}

/-- Replace the base coordinates by those of another point. -/
theorem replace_base (hb : AnalyticAt ℂ b a)
    (hr : ∀ᶠ x in 𝓝 a, finrank ℂ (fderiv ℂ b x).range = finrank ℂ (fderiv ℂ b a).range) :
    ∃ R : B × (ι → ℂ) → ι → ℂ, AnalyticAt ℂ R (b a,a) ∧
      (∀ᶠ x in 𝓝 a, R (b x,x) = x) ∧
      ∀ᶠ z in 𝓝 (a,a), b (R (b z.1,z.2)) = b z.1 := by
  obtain ⟨p,k,j,g,_,hg,left,_,fib⟩ := OAI.Analysis.AnalyticRank.exists_rank_chart hb hr
  let π : (ι → ℂ) →L[ℂ] (Fin k → ℂ) := (LinearMap.funLeft ℂ ℂ j).toContinuousLinearMap
  let e := fun z : B × (ι → ℂ) => (p z.1,π z.2)
  have he : AnalyticAt ℂ e (b a,a) :=
    ((p.analyticAt _).comp analyticAt_fst).prod ((π.analyticAt _).comp analyticAt_snd)
  refine ⟨g ∘ e,(show AnalyticAt ℂ g (e (b a,a)) from hg).comp he,left,?_⟩
  have h₁ : Tendsto (fun z : (ι → ℂ) × (ι → ℂ) => e (b z.1,z.2))
      (𝓝 (a,a)) (𝓝 (e (b a,a))) :=
    he.continuousAt.tendsto.comp ((hb.continuousAt.tendsto.comp continuousAt_fst.tendsto).prodMk_nhds continuousAt_snd.tendsto)
  have h₂ : Tendsto (fun z : (ι → ℂ) × (ι → ℂ) => e (b z.1,z.1))
      (𝓝 (a,a)) (𝓝 (e (b a,a))) :=
    he.continuousAt.tendsto.comp ((hb.continuousAt.tendsto.comp continuousAt_fst.tendsto).prodMk_nhds continuousAt_fst.tendsto)
  filter_upwards [h₁.eventually fib,h₂.eventually fib,continuousAt_fst.tendsto.eventually left] with z u v w
  exact u.trans (v.symm.trans (congrArg b w))

theorem propagate_fibre_germs (hb : AnalyticAt ℂ b a)
    (hr : ∀ᶠ x in 𝓝 a, finrank ℂ (fderiv ℂ b x).range = finrank ℂ (fderiv ℂ b a).range)
    (hf : AnalyticAt ℂ f a) (cz : ZC Z) (D : Set (ι → ℂ))
    (dense : ∀ W ∈ 𝓝 a, ∀ᶠ y in 𝓝 a, b y ∈ closure (b '' (D ∩ W)))
    (van : ∀ x ∈ D, ∀ᶠ y in 𝓝 x, b y = b x → f y ∈ Z) :
    ∀ᶠ y in 𝓝 a, f y ∈ Z := by
  obtain ⟨R,hR,left,fib⟩ := replace_base hb hr
  have eq := left.self_of_nhds
  have ht : AnalyticAt ℂ (f ∘ R) (b a,a) := (show AnalyticAt ℂ f (R (b a,a)) by rw [eq]; exact hf).comp hR
  have near : Tendsto (fun z : (ι → ℂ) × (ι → ℂ) => (b z.1,z.2))
      (𝓝 (a,a)) (𝓝 (b a,a)) :=
    (hb.continuousAt.tendsto.comp continuousAt_fst.tendsto).prodMk_nhds continuousAt_snd.tendsto
  obtain ⟨ε,hε,sub⟩ := Metric.mem_nhds_iff.mp (fib.and
    (near.eventually (ht.eventually_analyticAt.and hR.eventually_analyticAt)))
  let U := Metric.ball a ε
  have mem : a ∈ U := Metric.mem_ball_self hε
  have op : IsOpen U := Metric.isOpen_ball
  have pair {x y} (hx : x ∈ U) (hy : y ∈ U) : (x,y) ∈ Metric.ball (a,a) ε := by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨hx,hy⟩
  let W := U ∩ {x | R (b x,x) = x}
  have hw : W ∈ 𝓝 a := inter_mem (op.mem_nhds mem) left
  have all (x) (hx : x ∈ D ∩ W) (y) (hy : y ∈ U) : f (R (b x,y)) ∈ Z := by
    let g := fun z => f (R (b x,z))
    have hg : ∀ z ∈ U, HolAt g z := fun z hz => holAt_iff.mpr
      ((sub (pair hx.2.1 hz)).2.1.comp (analyticAt_const.prod analyticAt_id))
    have tend : Tendsto (fun z => R (b x,z)) (𝓝 x) (𝓝 x) := by
      have a' : AnalyticAt ℂ (fun z => R (b x,z)) x :=
        (sub (pair hx.2.1 hx.2.1)).2.2.comp (analyticAt_const.prod analyticAt_id)
      simpa only [show R (b x,x) = x from hx.2.2] using a'.continuousAt.tendsto
    have h : g ⁻¹' Z ∈ 𝓝 x := by
      filter_upwards [op.mem_nhds hx.2.1,tend.eventually (van x hx.1)] with z hz v
      exact v (sub (pair hx.2.1 hz)).1
    exact zcl_minimal (image_preimage_subset g Z) cz
      (zcl_image_subset_nhds op ((convex_ball ..).isConnected ⟨_,mem⟩) hg x hx.2.1 _ h
        (subset_zcl (mem_image_of_mem _ hy)))
  filter_upwards [dense W hw,op.mem_nhds mem,left] with y hy hU eq'
  have cont : ContinuousAt (fun t => f (R (t,y))) (b y) :=
    ((sub (pair hU hU)).2.1.comp (f := fun t => (t,y)) (analyticAt_id.prod analyticAt_const)).continuousAt
  rw [← eq']
  refine closure_minimal ?_ cz.isClosed (mem_closure_image (f := fun t => f (R (t,y))) cont hy)
  apply image_subset_iff.mpr
  ·
    rintro _ ⟨x,hx,rfl⟩
    exact all x hx y hU

end JSP1045
