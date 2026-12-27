import JSP1045.MotionDensity
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-! Restriction of an analytic motion to one parameter fibre.
The rank loss is bounded by the dimension of the parameter space. -/
noncomputable section
namespace JSP1045
open Filter Topology Module

variable {E B F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

omit [FiniteDimensional ℂ F] in
theorem rank_loss (D : E →ₗ[ℂ] F) (P : E →ₗ[ℂ] B) (R : E →ₗ[ℂ] E)
    (fix : ∀ v, P v = 0 → R v = v) :
    finrank ℂ D.range ≤ finrank ℂ (D.comp R).range + finrank ℂ B := by
  let J := D.domRestrict P.ker
  have incl : J.range ≤ (D.comp R).range := by
    rintro _ ⟨v,rfl⟩
    exact ⟨v,congrArg D (fix v v.prop)⟩
  let k : J.ker →ₗ[ℂ] D.ker :=
    (P.ker.subtype.comp J.ker.subtype).codRestrict _ (fun v => v.prop)
  have small := LinearMap.finrank_le_finrank_of_injective (f := k)
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : D.ker => z.val) h)))
  have h₁ := J.finrank_range_add_finrank_ker
  have h₂ := D.finrank_range_add_finrank_ker
  have h₃ := P.finrank_range_add_finrank_ker
  have h₄ := Submodule.finrank_le P.range
  have h₅ := Submodule.finrank_mono incl
  omega

omit [FiniteDimensional ℂ F] in
theorem vertical_rank {f : E → F} {b : E → B} {r : E → E} {a : E}
    (hf : AnalyticAt ℂ f a) (hr : AnalyticAt ℂ r a) (e : r a = a)
    (fix : ∀ v, fderiv ℂ b a v = 0 → fderiv ℂ r a v = v) :
    finrank ℂ (fderiv ℂ f a).range ≤
      finrank ℂ (fderiv ℂ (f ∘ r) a).range + finrank ℂ B := by
  have hh : DifferentiableAt ℂ f (r a) := by rw [e]; exact hf.differentiableAt
  rw [fderiv_comp a hh hr.differentiableAt,e]
  exact rank_loss (fderiv ℂ f a).toLinearMap (fderiv ℂ b a).toLinearMap
    (fderiv ℂ r a).toLinearMap fix

omit [FiniteDimensional ℂ E] in
theorem full_rank_near {b : E → B} {a : E}
    (hb : AnalyticAt ℂ b a) (ha : Function.Surjective (fderiv ℂ b a)) :
    ∀ᶠ x in 𝓝 a, finrank ℂ (fderiv ℂ b x).range = finrank ℂ (fderiv ℂ b a).range := by
  have top : (fderiv ℂ b a).range = ⊤ := LinearMap.range_eq_top.mpr ha
  filter_upwards [eventually_finrank_fderiv_ge hb] with x hx
  exact le_antisymm (by rw [top,finrank_top]; exact Submodule.finrank_le _) hx

end JSP1045
