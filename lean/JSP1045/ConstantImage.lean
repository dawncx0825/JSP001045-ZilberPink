import OAI.Analysis.AnalyticRank
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-! Constancy of the differential image along a local fiber at constant rank. -/
noncomputable section
namespace JSP1045

open Filter Topology Module

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- Pass from a coordinate space to an arbitrary finite-dimensional source. -/
theorem local_image_equations {f : E → F} {x : E} (hf : AnalyticAt ℂ f x)
    (hr : ∀ᶠ y in 𝓝 x, finrank ℂ (fderiv ℂ f y).range = finrank ℂ (fderiv ℂ f x).range) :
    ∃ φ : F → F, AnalyticAt ℂ φ (f x) ∧
      (∀ᶠ y in 𝓝 x, φ (f y) = 0) ∧
      (fderiv ℂ φ (f x)).ker ≤ (fderiv ℂ f x).range := by
  let := FiniteDimensional.complete ℂ F
  let e := (Module.finBasis ℂ E).equivFunL
  let g := f ∘ e.symm
  have range_eq (y : E) (hy : AnalyticAt ℂ f y) :
      (fderiv ℂ g (e y)).range = (fderiv ℂ f y).range := by
    have hy' : HasFDerivAt f (fderiv ℂ f y) (e.symm (e y)) := by
      rw [e.symm_apply_apply]
      exact hy.differentiableAt.hasFDerivAt
    have hd : HasFDerivAt g ((fderiv ℂ f y).comp e.symm.toContinuousLinearMap) (e y) :=
      hy'.comp (e y) e.symm.toContinuousLinearMap.hasFDerivAt
    rw [hd.fderiv]
    ext v
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨e.symm u,rfl⟩
    · rintro ⟨u,rfl⟩
      exact ⟨e u,congrArg _ (e.symm_apply_apply u)⟩
  have ha : AnalyticAt ℂ g (e x) :=
    (show AnalyticAt ℂ f (e.symm (e x)) by simpa using hf).comp
      (e.symm.toContinuousLinearMap.analyticAt _)
  have hg : ∀ᶠ z in 𝓝 (e x),
      finrank ℂ (fderiv ℂ g z).range = finrank ℂ (fderiv ℂ g (e x)).range := by
    have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
      simpa using e.symm.continuous.continuousAt (x := e x) |>.tendsto
    filter_upwards [ht.eventually (hf.eventually_analyticAt.and hr)] with z hz
    have h := range_eq (e.symm z) hz.1
    rw [e.apply_symm_apply] at h
    rw [h,range_eq x hf]
    exact hz.2
  obtain ⟨φ,hφ,h0,hle⟩ := OAI.Analysis.AnalyticRank.exists_local_image_equations ha hg
  have eq (y : E) : g (e y) = f y := congrArg _ (e.symm_apply_apply y)
  rw [eq] at hφ
  rw [eq, range_eq x hf] at hle
  refine ⟨φ,hφ,?_,hle⟩
  filter_upwards [(e.continuous.continuousAt (x := x)).eventually h0] with y hy
  rwa [eq] at hy

/-- For an analytic map of locally constant rank, nearby points in a fiber
have the same differential image in the target. -/
theorem constant_image {f : E → F} {x : E} (hf : AnalyticAt ℂ f x)
    (hr : ∀ᶠ y in 𝓝 x, finrank ℂ (fderiv ℂ f y).range = finrank ℂ (fderiv ℂ f x).range) :
    ∀ᶠ y in 𝓝 x, f y = f x → (fderiv ℂ f y).range = (fderiv ℂ f x).range := by
  let := FiniteDimensional.complete ℂ F
  obtain ⟨φ,hφ,h0,hle⟩ := local_image_equations hf hr
  filter_upwards [hf.eventually_analyticAt, hr, h0.eventually_nhds] with y hy hrank heq
  intro h
  refine Submodule.eq_of_le_of_finrank_eq (le_trans ?_ hle) hrank
  rw [← h] at hφ ⊢
  have hd := hφ.differentiableAt.hasFDerivAt.comp y hy.differentiableAt.hasFDerivAt
  have dz := hd.unique ((hasFDerivAt_const (0 : F) y).congr_of_eventuallyEq heq)
  rintro _ ⟨v,rfl⟩
  exact DFunLike.congr_fun dz v

#print axioms constant_image
end JSP1045
