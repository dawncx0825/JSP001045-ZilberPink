import JSP1045.VerticalRank
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-! Parameter points obtained from a dense set on an analytic section. -/
noncomputable section
namespace JSP1045
open Filter Topology Module Set
variable {E B F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup F] [NormedSpace ℂ F]
  {f : E → F} {g : F → E} {x : F} {b : F →L[ℂ] B} {Z D : Set F} {s : B → F}

theorem section_surj (hf : AnalyticAt ℂ f (g x))
    (hg : AnalyticAt ℂ g x) (lift : ∀ᶠ z in 𝓝[Z] x, f (g z) = z)
    (hs : AnalyticAt ℂ s (b x)) (eq : s (b x) = x)
    (inv : ∀ᶠ t in 𝓝 (b x), s t ∈ Z ∧ b (s t) = t) :
    Function.Surjective (fderiv ℂ (b ∘ f) (g x)) := by
  have ts : Tendsto s (𝓝 (b x)) (𝓝[Z] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [eq] using hs.continuousAt.tendsto,inv.mono fun _ h => h.1⟩
  have e : (b ∘ f) ∘ (g ∘ s) =ᶠ[𝓝 (b x)] id := by
    filter_upwards [ts.eventually lift,inv] with y h h'
    exact (congrArg b h).trans h'.2
  have df := ((b.analyticAt _).comp hf).differentiableAt.hasFDerivAt
  have dg := ((show AnalyticAt ℂ g (s (b x)) by rw [eq]; exact hg).comp hs).differentiableAt.hasFDerivAt
  have hd : HasFDerivAt (b ∘ f) (fderiv ℂ (b ∘ f) (g x)) ((g ∘ s) (b x)) := by
    rw [Function.comp_apply,eq]
    exact df
  have h := (hd.comp _ dg).unique ((hasFDerivAt_id _).congr_of_eventuallyEq e)
  exact fun v => ⟨_,DFunLike.congr_fun h v⟩

theorem section_dense (hf : AnalyticAt ℂ f (g x))
    (hg : AnalyticAt ℂ g x) (hx : x ∈ Z) (lift : ∀ᶠ z in 𝓝[Z] x, f (g z) = z)
    (hs : AnalyticAt ℂ s (b x)) (eq : s (b x) = x)
    (inv : ∀ᶠ t in 𝓝 (b x), s t ∈ Z ∧ b (s t) = t)
    (dense : ∀ᶠ z in 𝓝[Z] x, z ∈ closure D)
    (sub : D ⊆ Z) (W : Set E) (hw : W ∈ 𝓝 (g x)) :
    ∀ᶠ y in 𝓝 (g x), b (f y) ∈ closure ((b ∘ f) '' ((g '' D) ∩ W)) := by
  have hfg := lift.self_of_nhdsWithin hx
  have t : Tendsto (b ∘ f) (𝓝 (g x)) (𝓝 (b x)) := by
    simpa only [Function.comp_apply,hfg] using (b.continuous.continuousAt.comp hf.continuousAt).tendsto
  have ts : Tendsto s (𝓝 (b x)) (𝓝[Z] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [eq] using hs.continuousAt.tendsto,inv.mono fun _ h => h.1⟩
  have keep : ∀ᶠ z in 𝓝[Z] x, g z ∈ W ∧ f (g z) = z :=
    ((hg.continuousAt.eventually (show ∀ᶠ z in 𝓝 (g x), z ∈ W from hw)).filter_mono
      nhdsWithin_le_nhds).and lift
  have loc : ∀ᶠ z in 𝓝[Z] x, z ∈ closure {w ∈ D | g w ∈ W ∧ f (g w) = w} := by
    have h0 := (eventually_nhdsWithin_iff.mp keep).eventually_nhds
    filter_upwards [dense,h0.filter_mono nhdsWithin_le_nhds] with z hz hk
    rw [mem_closure_iff_frequently] at hz ⊢
    exact (hz.and_eventually hk).mono fun _ hh => ⟨hh.1,hh.2 (sub hh.1)⟩
  filter_upwards [t.eventually inv,t.eventually (ts.eventually loc)] with y h h'
  have incl : b '' {w ∈ D | g w ∈ W ∧ f (g w) = w} ⊆ (b ∘ f) '' ((g '' D) ∩ W) := by
    rintro _ ⟨w,⟨hd,hw',ew⟩,rfl⟩
    exact ⟨g w,⟨mem_image_of_mem g hd,hw'⟩,congrArg b ew⟩
  change (b ∘ f) y ∈ _
  rw [← h.2]
  exact closure_mono incl (mem_closure_image b.continuous.continuousAt h')

end JSP1045
