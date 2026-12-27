import JSP1045.PinkThetaMean
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
namespace JSP1045.Jacobi
open Topology Filter Set MeasureTheory OAI.NumberTheory.Transcendence.Exponential.Siegel
variable {g : ℕ} {f : V g → ℂ}

theorem Periods.diff_mean (p : Periods f) (d : ContDiff ℂ 1 f) :
    Differentiable ℂ (mean f) := by
  let F (z : V g) (x : U g) := fderiv ℂ f (z + rc (rep x))
  have hf (z : V g) (x : U g) : HasFDerivAt (fun y => lift f y x) (F z x) z :=
    ((d.differentiable one_ne_zero _).hasFDerivAt.comp z
      ((hasFDerivAt_id z).add_const (rc (rep x)))) 
  have cf : Continuous (Function.uncurry F) := by
    rw [← (IsOpenQuotientMap.id.prodMap open_wrap).continuous_comp_iff]
    have e : (Function.uncurry F) ∘ Prod.map id wrap =
        fun q : V g × (Fin g → ℝ) => fderiv ℂ f (q.1 + rc q.2) := by
      funext q
      have h := hf q.1 (wrap q.2)
      simp only [p.eval] at h
      exact h.unique (show HasFDerivAt (fun y => f (y + rc q.2))
          (fderiv ℂ f (q.1 + rc q.2)) q.1 from
        ((d.differentiable one_ne_zero _).hasFDerivAt.comp q.1
          ((hasFDerivAt_id q.1).add_const (rc q.2))))
    rw [e]
    exact (d.continuous_fderiv one_ne_zero).comp (continuous_fst.add
      (continuous_pi fun i => Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_snd)))
  intro z
  obtain ⟨B,hB⟩ := ((isCompact_closedBall z 1).prod (isCompact_univ (X := U g))).exists_bound_of_continuousOn
    cf.continuousOn
  have aux := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := (volume : Measure (U g)))
    (F := lift f) (F' := F) (bound := fun _ => B) (Metric.closedBall_mem_nhds z zero_lt_one)
    (.of_forall fun y => (p.cont d.continuous y).aestronglyMeasurable)
    ((p.cont d.continuous z).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((cf.comp (continuous_const.prodMk continuous_id : Continuous (fun x : U g => (z,x)))).aestronglyMeasurable)
    (.of_forall fun x y hy => hB (y,x) ⟨hy,mem_univ _⟩)
    (integrable_const _) (.of_forall fun x y _ => hf y x)
  exact aux.differentiableAt

theorem Periods.const (p : Periods f) (d : ContDiff ℂ 1 f) (x y : V g) :
    mean f x = mean f y := by
  apply is_const_of_fderiv_eq_zero (p.diff_mean d) _ x y
  intro z
  let L := fderiv ℂ (mean f) z
  have hr (a : Fin g → ℝ) : L (rc a) = 0 := by
    have t : HasDerivAt (fun u : ℝ => z + u • rc a) (rc a) 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (rc a)).const_add z
    have h : HasFDerivAt (mean f) (L.restrictScalars ℝ) (z + (0:ℝ) • rc a) := by
      rw [zero_smul, add_zero]
      exact ((p.diff_mean d z).hasFDerivAt.restrictScalars ℝ)
    have k := h.comp_hasDerivAt (0 : ℝ) t
    have e : (mean f) ∘ (fun u : ℝ => z + u • rc a) = fun _ => mean f z := by
      funext u
      simp only [Function.comp_apply,show u • rc a = rc (u • a) by ext; simp [rc,Complex.real_smul]]
      exact p.real z _
    rw [e] at k
    exact k.unique (hasDerivAt_const _ _)
  apply ContinuousLinearMap.ext
  intro w
  change L w = 0
  rw [show w = rc (fun i => (w i).re) + Complex.I • rc (fun i => (w i).im) by
        funext i; simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,rc]; rw [mul_comm,Complex.re_add_im],map_add,map_smul,hr,hr,smul_zero,add_zero]

end JSP1045.Jacobi
#print axioms JSP1045.Jacobi.Periods.const
