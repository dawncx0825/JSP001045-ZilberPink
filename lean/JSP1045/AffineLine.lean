module
public import JSP1045.AffineOrbit
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! Linewise Liouville argument. A continuous nonvanishing function on
affine space whose pullback to a finite invariant cover is holomorphic
along arcs and has polynomial growth must be constant. -/
@[expose] public noncomputable section
namespace JSP1045.AffineUnit
open _root_.Topology Filter Set Function Asymptotics Bornology Polynomial
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink.Coefficients

private def radius : Growth ℂ := ⟨fun z => 2 + ‖z‖,fun _ =>
  le_add_of_nonneg_right (norm_nonneg _)⟩

private lemma bound_poly (p : ℂ[X]) : radius.Bound (fun z => p.eval z) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add] using hp.add hq
  | monomial n a =>
    simp only [eval_monomial]
    have e : radius.Bound (fun z : ℂ => z) :=
      ⟨1,fun z => by rw [pow_one]; exact le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)⟩
    exact (Growth.const a).mul (Growth.bound_iff_soft.mpr (e.soft.pow n))

private lemma line_const {f : ℂ → ℂ} (h : Differentiable ℂ f)
    (b : radius.Bound f) (nz : ∀ z, f z ≠ 0) (z w : ℂ) : f z = f w := by
  obtain ⟨n,hn⟩ := b
  have bo : f =O[cobounded ℂ] (· ^ n) := by
    refine isBigO_iff.mpr ⟨3^n,?_⟩
    filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 1)] with t ht
    rw [norm_pow,← mul_pow]
    exact (hn t).trans (pow_le_pow_left₀ (radius.nonneg t)
      (show 2 + ‖t‖ ≤ 3 * ‖t‖ by linarith) _)
  obtain ⟨p,_,he⟩ := h.exists_polynomial_of_isBigO bo
  have hd : p.degree = 0 := by
    by_contra nd
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_root p nd
    exact nz a ((he a).trans ha)
  rw [he,he,eq_C_of_natDegree_eq_zero (show p.natDegree = 0 by simp [natDegree,hd])]
  simp

variable {k B : Type} [Field k] [CommRing B] [Algebra k B] {σ : k →+* ℂ}

section
variable {R : Type} [CommRing R] [Algebra k R] [Algebra R B]
    [IsScalarTower k R B] [Algebra.IsIntegral R B]
    [Finite (B ≃ₐ[R] B)] [Algebra.IsInvariant R B (B ≃ₐ[R] B)]
    {N : Sol σ R → ℂ}

lemma through (hq : IsQuotientMap (res R (σ := σ) (B := B)))
    (c : Continuous N) (nz : ∀ x, N x ≠ 0)
    (hol : AlongArcs (N ∘ res R (B := B))) (bound : Controlled (N ∘ res R (B := B)))
    {r : R} (hr : ∀ x : Sol σ B, res R x r ≠ 0 → ∀ g : B ≃ₐ[R] B, twist g x = x → g = 1)
    (l : R →+* ℂ[X]) (p : ℂ → Sol σ R) (e : ∀ z a, p z a = (l a).eval z)
    (h : p 0 r ≠ 0) : N (p 0) = N (p 1) := by
  have cp : Continuous p := (Sol.continuous_iff _).mpr fun a => by
    simp_rw [e]; exact (l a).differentiable.continuous
  have cn : Continuous (N ∘ p) := c.comp cp
  have hn : l r ≠ 0 := by intro h0; exact h (by rw [e,h0,eval_zero])
  have diff : Differentiable ℂ (N ∘ p) := by
    intro x
    refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      ?_ cn.continuousAt).differentiableAt
    have freq : ∀ᶠ y in cofinite, ¬ (l r).IsRoot y := by
      rw [eventually_cofinite]
      simpa using Polynomial.finite_setOfPred_isRoot hn
    filter_upwards [freq.filter_mono (nhdsNE_le_cofinite (a := x))] with y hy
    obtain ⟨t,ht⟩ := hq.surjective (p y)
    obtain ⟨w,hw,cw⟩ := local_lift hq (x := t) (hr t (by rw [ht,e];exact hy))
    rw [ht] at cw
    have ct : ∀ᶠ z in 𝓝 y, ContinuousAt (w ∘ p) z :=
      (cp.continuousAt.eventually cw).mono fun z hz => hz.comp cp.continuousAt
    have ev (z a) : (w ∘ p) z (algebraMap R B a) = (l a).eval z :=
      (DFunLike.congr_fun (hw (p z)) a).trans (e z a)
    have d := hol _ y ct.self_of_nhds (lift_hol ct l ev)
    have eq : (N ∘ res R) ∘ (w ∘ p) = N ∘ p := funext fun z => congrArg N (hw (p z))
    rwa [eq] at d
  have cost : radius.Bound (N ∘ p) := by
    choose w hw using fun z => hq.surjective (p z)
    refine (bound radius w (lift_bound (R := R) radius w ?_)).congr (fun z => congrArg N (hw z))
    exact fun a => (bound_poly (l a)).congr fun z =>
      ((DFunLike.congr_fun (hw z) a).trans (e z a)).symm
  exact line_const diff cost (fun z => nz _) 0 1

end
end JSP1045.AffineUnit
#print axioms JSP1045.AffineUnit.through
