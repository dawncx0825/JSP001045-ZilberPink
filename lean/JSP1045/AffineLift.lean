module
import all OAI.NumberTheory.Transcendence.Geo.An.IntegralFunction
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.ModerateGrowth
public import OAI.NumberTheory.Transcendence.Geo.An.SolDense
public import OAI.NumberTheory.Transcendence.Shared.Liouville
public import Mathlib.Analysis.Polynomial.CauchyBound
public import Mathlib.Analysis.Complex.RemovableSingularity

/-
SPDX-License-Identifier: Apache-2.0
Local versions of the simple-root and Cauchy bound arguments adapted
from OpenAI/math, OpenAI and contributors,
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Geo/An/IntegralFunction.lean
-/

/-! Growth transfers through an integral extension, and a locally
continuous lift of a polynomially parametrized line is holomorphic. -/
@[expose] public noncomputable section
namespace JSP1045.AffineUnit

open _root_.Topology Filter Polynomial Asymptotics Bornology Set
open scoped NNReal
open OAI.NumberTheory.Transcendence Analytic
open OAI.AlgebraicGeometry.ZilberPink.Coefficients

variable {k R B : Type} [Field k] [CommRing R] [CommRing B]
    [Algebra k B] [Algebra R B]
    {σ : k →+* ℂ}

def Controlled (F : Sol σ B → ℂ) : Prop :=
  ∀ {T : Type} (b : Growth T) (x : T → Sol σ B),
    (∀ a, b.Bound (fun t => x t a)) → b.Bound (F ∘ x)

def AlongArcs (F : Sol σ B → ℂ) : Prop :=
  ∀ (x : ℂ → Sol σ B) (z : ℂ), ContinuousAt x z →
    (∀ a, AnalyticAt ℂ (fun t => x t a) z) → DifferentiableAt ℂ (F ∘ x) z

variable [Algebra.IsIntegral R B]

lemma lift_bound {T : Type} (b : Growth T) (x : T → Sol σ B)
    (h : ∀ r : R, b.Bound (fun t => x t (algebraMap R B r))) (a : B) :
    b.Bound (fun t => x t a) := by
  obtain ⟨p,hp,e⟩ := Algebra.IsIntegral.isIntegral (R := R) a
  have hc (i) : b.Bound (fun t => ‖x t (algebraMap R B (p.coeff i))‖) :=
    Growth.bound_iff_soft.mpr (h _).soft.norm
  have w := (Growth.sum (s := Finset.range p.natDegree) (fun i _ => hc i)).add (Growth.const 1)
  apply Growth.bound_iff_soft.mpr
  refine w.soft.of_le (.of_forall fun t => ?_)
  let r := (x t).toRingHom.comp (algebraMap R B)
  have hm := hp.map r
  have he : p.eval₂ r (x t a) = 0 :=
    (p.hom_eval₂ (algebraMap R B) (x t).toRingHom a).symm.trans (by rw [e,map_zero])
  have h' := Polynomial.IsRoot.norm_lt_cauchyBound hm.ne_zero
    (a := x t a) (by simpa [IsRoot, eval_map] using he)
  rw [cauchyBound,hm.leadingCoeff,nnnorm_one,div_one,hp.natDegree_map] at h'
  have hr : ‖x t a‖₊ ≤ (∑ i ∈ Finset.range p.natDegree, ‖r (p.coeff i)‖₊) + 1 := by
    refine h'.le.trans (add_le_add (Finset.sup_le fun i hi => ?_) le_rfl)
    rw [coeff_map]
    exact Finset.single_le_sum (f := fun i => ‖r (p.coeff i)‖₊) (fun _ _ => bot_le) hi
  simpa [r] using NNReal.coe_le_coe.mpr hr

private lemma diff {f : ℂ → ℂ} {x : ℂ} (hc : ContinuousAt f x) {q : ℂ[X][X]}
    (h : ∀ᶠ z in 𝓝 x, eval₂ (evalRingHom z) (f z) q = 0)
    (h' : eval₂ (evalRingHom x) (f x) (derivative q) ≠ 0) :
    DifferentiableAt ℂ f x := by
  let b := C (f x)
  let p := -q.eval b
  obtain ⟨r,hr⟩ : X - C b ∣ q + C p :=
    dvd_iff_isRoot.mpr (by simp [IsRoot,p])
  replace hr : q = (X - C b) * r - C p := eq_sub_iff_add_eq.mpr hr
  let g (z) := eval₂ (evalRingHom z) (f z) r
  have hg : ContinuousAt g x := by
    unfold g
    clear hr g
    induction r using Polynomial.induction_on' with
    | add p q hp hq => simp only [eval₂_add]; exact hp.add hq
    | monomial n a =>
      simp only [eval₂_monomial]
      exact a.differentiable.continuous.continuousAt.mul (hc.pow _)
  have gx : g x ≠ 0 := by
    rw [hr] at h'
    simpa [eval₂_add,eval₂_mul,b,g] using h'
  have e : ∀ᶠ z in 𝓝 x, (f z - f x) * g z = p.eval z := by
    rw [hr] at h
    simpa [eval₂_mul,b,g,sub_eq_zero] using h
  have px : p.eval x = 0 := by simpa using e.self_of_nhds.symm
  refine (hasDerivAt_iff_tendsto_slope.mpr
    (((hasDerivAt_iff_tendsto_slope.mp (p.hasDerivAt x)).div
      hg.continuousWithinAt gx).congr' ?_)).differentiableAt
  filter_upwards [mem_nhdsWithin_of_mem_nhds (e.and (hg.eventually_ne gx))] with z hz
  simp [slope,px,← hz.1,← mul_assoc,hz.2]

lemma lift_hol {x : ℂ → Sol σ B} {w : ℂ} (hx : ∀ᶠ z in 𝓝 w, ContinuousAt x z)
    (l : R →+* ℂ[X]) (he : ∀ z r, x z (algebraMap R B r) = (l r).eval z)
    (a : B) : AnalyticAt ℂ (fun z => x z a) w := by
  obtain ⟨p,hp,e⟩ := Algebra.IsIntegral.isIntegral (R := R) a
  have hf (z : ℂ) : (p.map l).eval₂ (evalRingHom z) (x z a) = 0 := by
    rw [eval₂_map, show (evalRingHom z).comp l = (x z).toRingHom.comp (algebraMap R B)
      from RingHom.ext (fun r => (he z r).symm)]
    exact (p.hom_eval₂ (algebraMap R B) (x z).toRingHom a).symm.trans (by rw [e,map_zero])
  obtain ⟨q,hq⟩ := IntegralFunction.exists_simple (hp.map l).ne_zero hf
  have c : ∀ᶠ z in 𝓝 w, ContinuousAt (fun t => x t a) z :=
    hx.mono fun _ h => (Sol.continuous_apply a).continuousAt.comp h
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ c.self_of_nhds
  filter_upwards [hq.filter_mono (nhdsNE_le_cofinite (a := w)),
    c.filter_mono nhdsWithin_le_nhds] with y hy cy
  exact diff cy (((isClosed_compl_iff.mp (mem_cofinite.mp hq).isClosed).eventually_mem hy).mono
    fun _ hz => hz.1) hy.2

end JSP1045.AffineUnit
#print axioms JSP1045.AffineUnit.lift_bound
#print axioms JSP1045.AffineUnit.lift_hol
