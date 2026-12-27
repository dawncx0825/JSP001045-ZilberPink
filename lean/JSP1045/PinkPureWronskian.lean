import JSP1045.PinkPureCover
import OAI.NumberTheory.Transcendence.Geo.An.IFT
import OAI.NumberTheory.Transcendence.Shared.AnalyticMatrix

/-! Detection of first jets by analytic tests without division by the
denominator. The coordinates in the complementary directions may approach
a face where the entire family vanishes. -/

noncomputable section
namespace JSP1045.PinkBridge.ZeroTests
open OAI.NumberTheory.Transcendence Analytic Set Filter Topology Function

variable {κ α ι : Type} [Fintype κ] [Fintype α] [Fintype ι]

def wr (R : (α → ℂ) →L[ℂ] (κ → ℂ)) (a : (κ → ℂ) → ι → ℂ)
    (b : (κ → ℂ) → ℂ) (z : κ → ℂ) : (α → ℂ) →ₗ[ℂ] (ι → ℂ) :=
  (b z • (fderiv ℂ a z).toLinearMap -
    (fderiv ℂ b z).toLinearMap.smulRight (a z)) ∘ₗ R.toLinearMap

variable {a : (κ → ℂ) → ι → ℂ} {b : (κ → ℂ) → ℂ} {x : κ → ℂ}
  (R : (α → ℂ) →L[ℂ] (κ → ℂ))

lemma wr_apply (v) : wr R a b x v = b x • fderiv ℂ a x (R v) -
    (fderiv ℂ b x (R v)) • a x := rfl

lemma wr_hol (ha : AnalyticAt ℂ a x) (hb : AnalyticAt ℂ b x) (v) :
    AnalyticAt ℂ (fun z => wr R a b z v) x := by
  simp only [wr_apply]
  exact (hb.smul (Analytic.AnalyticAt.clm_apply ha.fderiv analyticAt_const)).sub
    ((Analytic.AnalyticAt.clm_apply hb.fderiv analyticAt_const).smul ha)

def minorTest (a : (κ → ℂ) → ι → ℂ) (b : (κ → ℂ) → ℂ)
    (p : (ι → ℂ) →ₗ[ℂ] (α → ℂ)) (z : κ → ℂ) :=
  b z * LinearMap.det (p ∘ₗ wr R a b z)

lemma minor_hol (ha : AnalyticAt ℂ a x) (hb : AnalyticAt ℂ b x) (p) :
    AnalyticAt ℂ (minorTest R a b p) x := by
  unfold minorTest
  refine hb.mul ?_
  let d := Module.finBasis ℂ (α → ℂ)
  simp_rw [← LinearMap.det_toMatrix d]
  refine analyticAt_det _ (fun i j => ?_)
  simp_rw [LinearMap.toMatrix_apply]
  exact ((d.coord i).toContinuousLinearMap.analyticAt _).comp
    ((p.toContinuousLinearMap.analyticAt _).comp (wr_hol R ha hb (d j)))

lemma minor_iff : (∃ p, minorTest R a b p x ≠ 0) ↔ b x ≠ 0 ∧ Injective (wr R a b x) := by
  simp only [minorTest,mul_ne_zero_iff]
  constructor
  · rintro ⟨p,n,w⟩
    have t := (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr w)
    exact ⟨n,Injective.of_comp (f := p) ((Module.End.isUnit_iff _).mp t).1⟩
  · rintro ⟨n,w⟩
    obtain ⟨p,e⟩ := (wr R a b x).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr w)
    exact ⟨p,n,by simp [e]⟩

lemma wr_eq {f : (α → ℂ) → ι → ℂ} (ha : AnalyticAt ℂ a x)
    (hb : AnalyticAt ℂ b x) (hf : HolAt f 0)
    (rel : ∀ᶠ v in 𝓝 0, a (x + R v) = b (x + R v) • f v) (v : α → ℂ) :
    wr R a b x v = (b x)^2 • fderiv ℂ f 0 v := by
  have arg : HasFDerivAt (fun v => x + R v) R 0 := R.hasFDerivAt.const_add x
  have A : HasFDerivAt (fun v => a (x + R v)) ((fderiv ℂ a x).comp R) 0 := by
    have e := ha.differentiableAt.hasFDerivAt
    exact (show HasFDerivAt a _ (x + R 0) by simpa using e).comp 0 arg
  have B : HasFDerivAt (fun v => b (x + R v)) ((fderiv ℂ b x).comp R) 0 := by
    have e := hb.differentiableAt.hasFDerivAt
    exact (show HasFDerivAt b _ (x + R 0) by simpa using e).comp 0 arg
  have d := DFunLike.congr_fun (A.unique ((B.smul hf.analyticAt.differentiableAt.hasFDerivAt).congr_of_eventuallyEq rel)) v
  simp only [map_zero,add_zero,ContinuousLinearMap.comp_apply,add_apply,
    smul_apply,ContinuousLinearMap.smulRight_apply] at d
  have e : a x = b x • f 0 := by simpa using rel.self_of_nhds
  rw [wr_apply,d,e,smul_add,smul_comm (b x) (fderiv ℂ b x (R v)),add_sub_cancel_right,← mul_smul,← sq]

theorem detect_jet {f : (α → ℂ) → ι → ℂ} (ha : AnalyticAt ℂ a x)
    (hb : AnalyticAt ℂ b x) (hf : HolAt f 0)
    (rel : ∀ᶠ v in 𝓝 0, a (x + R v) = b (x + R v) • f v) (ne : b x ≠ 0) :
    (∃ p, minorTest R a b p x ≠ 0) ↔ HolImmersionAt f 0 := by
  rw [minor_iff,holImmersionAt_iff_fderiv,and_iff_right ne,and_iff_right hf]
  constructor
  · intro h u v e
    apply h
    rw [wr_eq R ha hb hf rel,wr_eq R ha hb hf rel,e]
  · intro h u v e
    apply h
    rw [wr_eq R ha hb hf rel,wr_eq R ha hb hf rel] at e
    exact smul_right_injective _ (pow_ne_zero 2 ne) e

end JSP1045.PinkBridge.ZeroTests
#print axioms JSP1045.PinkBridge.ZeroTests.minor_hol
#print axioms JSP1045.PinkBridge.ZeroTests.minor_iff
#print axioms JSP1045.PinkBridge.ZeroTests.wr_eq

#print axioms JSP1045.PinkBridge.ZeroTests.detect_jet
