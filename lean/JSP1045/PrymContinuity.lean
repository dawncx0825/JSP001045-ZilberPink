/-
SPDX-License-Identifier: Apache-2.0
The polynomial and localization calculations adapt OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/
  OAI/NumberTheory/Transcendence/IteratedPeriods/DiskDetection.lean
  OAI/NumberTheory/Transcendence/IteratedPeriods/RationalPrincipalOpen.lean
  OAI/NumberTheory/Transcendence/IteratedPeriods/GaussManinBundle.lean
Changes for JSP1045. Construct flat Betti frames from arbitrary sheets and
derive continuity directly using local differentiability.
-/
module
public import JSP1045.PrymFrames
public import JSP1045.DiffLocal
public import JSP1045.DiffCoords
import OAI.NumberTheory.Transcendence.Geo.Deligne.BaseChange
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.Analysis.Matrix.Normed

noncomputable section
namespace JSP1045.Prym

open OAI.NumberTheory.Transcendence AlgebraicGeometry CategoryTheory Cell Matrix Module
open IteratedPeriods PeriodBounds.GeometricFamilies PeriodDerivatives
open Filter Topology KaehlerDifferential
open scoped Matrix.Norms.Elementwise unitInterval

variable {ι : Type} [Fintype ι] {B : RationalPrincipalOpen ι}
  {X : CohomologyFamily B} {n : Type} {U : Set (ι → ℂ)}

open MvPolynomial in
private lemma analyticAt_eval (p : MvPolynomial ι ℚ) (x : ι → ℂ) :
    AnalyticAt ℂ (fun y => aeval y p) x := by
  induction p using MvPolynomial.induction_on with
  | C => simp only [aeval_C]; exact analyticAt_const
  | add _ _ hp hq => simp only [map_add]; exact hp.add hq
  | mul_X _ _ hp =>
    simp only [map_mul, aeval_X]
    exact hp.mul ((ContinuousLinearMap.proj _ : (ι → ℂ) →L[ℂ] ℂ).analyticAt _)

variable (ho : IsOpen U) (J : (ι → ℂ) → B.domain) (he : ∀ x ∈ U, (J x).val = x)

private def test (ho : IsOpen U) (J : (ι → ℂ) → B.domain)
    (he : ∀ x ∈ U, (J x).val = x) : LocalEvaluationFamily ℚ (ι → ℂ) B.R where
  U := U
  op := ho
  g y := B.evaluate (J y)
  base _ _ := Subsingleton.elim ..
  hol a := by
    obtain ⟨n,p,h⟩ := IsLocalization.Away.surj B.poly a
    intro x hx
    have hn : MvPolynomial.aeval x B.poly ≠ (0 : ℂ) := he x hx ▸ (J x).property
    refine ((analyticAt_eval p x).div ((analyticAt_eval B.poly x).pow n) (pow_ne_zero n hn)).congr ?_
    filter_upwards [ho.mem_nhds hx] with y hy
    apply Eq.symm
    conv_rhs => rw [← he y hy]
    exact (eq_div_iff (pow_ne_zero n (J y).property)).mpr (by
      simpa only [map_mul, map_pow, B.evaluate_poly] using congrArg (B.evaluate (J y)) h)

private def incl (J : (ι → ℂ) → B.domain) (he : ∀ x ∈ U, (J x).val = x) :
    C(U, B.domain) := ⟨fun x => J x, continuous_induced_rng.mpr
      (by simpa only [Function.comp_def, he _ (Subtype.property _)] using
        (continuous_subtype_val : Continuous (@Subtype.val (ι → ℂ) (· ∈ U))))⟩

omit [Fintype ι] in
private lemma flat {V : Type} [TopologicalSpace V] {u : C(V,B.domain)} (s : X.Sheet n u)
    (p : C(I,V)) (j : n) :
    ∃ w, ∀ t, X.cell.evB ℚ X.d (B.toPoint.comp (u.comp p)) t rfl w = s.b (p t) j := by
  obtain ⟨w,hw⟩ :=
    (X.stiff.evEquiv ℚ X.d (u.comp p) 0 (.interval _) rfl).surjective (s.b (p 0) j)
  refine ⟨w,fun t => ?_⟩
  let path : Path (0 : I) t := ⟨⟨fun x => x * t, by fun_prop⟩, zero_mul _, one_mul _⟩
  let a := Path.Homotopic.Quotient.mk path
  have q := X.stiff.tr_map_ev ℚ X.d (u.comp p) a w
  rw [← q]
  change X.transport ℚ (a.map (u.comp p)) _ = _
  rw [Cell.Stiff.evEquiv_apply] at hw
  rw [hw]
  exact ((X.transportFrame_apply _ _ _).symm.trans (DFunLike.congr_fun ((s.pull p).travels a) j))

private def frame (s : X.Sheet n (incl J he)) :
    FlatBettiFrame (test ho J he) X.cell X.d n where
  b := s.b
  flat := flat s


variable [Geo.Comparison] [Betti.AnRegular] [BettiMarkingLaws] [Fintype n] [DecidableEq n]

omit [Fintype ι] [Fintype n] [DecidableEq n] [Geo.Comparison] [Betti.AnRegular] [BettiMarkingLaws] in
private lemma diffbasis (B : RationalPrincipalOpen ι) :
    ∃ b : Basis ι B.R Ω[B.R⁄ℚ], ∀ i, b i = D ℚ B.R (B.coordinate i) := by
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := B.R) (Submonoid.powers B.poly)
  have bc := (isBaseChange_of_formallyEtale ℚ (MvPolynomial ι ℚ) B.R).isBC
  refine ⟨bc.basis (mvPolynomialBasis ℚ ι), fun i => ?_⟩
  rw [IsBC.basis_apply, mvPolynomialBasis_apply, map_D]; rfl

omit [DecidableEq n] in
private lemma analytic_single (A : SchFT B.R) [Smooth A.π] [IsProjective A.π] (d : ℤ)
    (fin : Module.Finite B.R ((single A).HN d))
    {t : LocalEvaluationFamily ℚ (ι → ℂ) B.R}
    (R : FlatBettiFrame t (single A) d n) (x) (hx : x ∈ t.U) (u) :
    AnalyticAt ℂ (fun y => R.view y u) x := by
  have : Algebra.Smooth ℚ (MvPolynomial ι ℚ) := {}
  have : Algebra.Smooth (MvPolynomial ι ℚ) B.R := .of_isLocalization_Away B.poly
  have : Algebra.Smooth ℚ B.R := .comp ℚ (MvPolynomial ι ℚ) _
  obtain ⟨b,hb⟩ := diffbasis B
  obtain ⟨a,ax⟩ := Variation.axes_of_coordinates ℚ B.R B.coordinate b hb
  let F : Discrete Unit ⥤ SchFT B.R := (Functor.const _).obj A
  let W := Cell.single (Discrete.mk ())
  let e : single A ≅ W.map F := (mapSingleIso F _).symm
  have c : Compatible (single A) := Compatible.single (SnPair.compact A)
  obtain ⟨Z,⟨g⟩⟩ := c
  have c' : Compatible (W.map F) := ⟨Z, ⟨g ≪≫ e⟩⟩
  have c0 : Compatible (single A) := ⟨Z,⟨g⟩⟩
  have sm (j) : Smooth (F.obj j).π := inferInstanceAs (Smooth A.π)
  have onto : Function.Surjective (pullN d e.inv) :=
    (Cx.iso_qiso (pullIso (Geo.N B.R) e.symm) d).surjective
  have fi := Module.Finite.of_surjective (pullN d e.inv) onto
  obtain ⟨w,hw⟩ := (Cx.iso_qiso (pullIso (Geo.N B.R) e) d).surjective u
  change pullN d e.hom w = u at hw
  subst u
  exact (R.diff W F e sm (BettiMarkingLaws.solid c0)
    (BettiMarkingLaws.solid c') fi ax hx w).1

omit [DecidableEq n] in
private lemma analytic (A : SchFT B.R) [Smooth A.π] [IsProjective A.π]
    {Z : Cell (SchFT B.R)} (d : ℤ) (h : Z = single A)
    (fin : Module.Finite B.R (Z.HN d))
    {t : LocalEvaluationFamily ℚ (ι → ℂ) B.R}
    (R : FlatBettiFrame t Z d n) (x) (hx : x ∈ t.U) (u) :
    AnalyticAt ℂ (fun y => R.view y u) x := by
  subst Z
  exact analytic_single A d fin R x hx u


omit [Betti.AnRegular] [BettiMarkingLaws] in
private lemma value (s : X.Sheet n (incl J he)) (e : X.Frame n)
    (cal : PeriodTest X) (x : U) (i j) :
    (frame ho J he s).view x (e j) i = ((X.comparison e (s.b x))⁻¹).val i j := by
  have hp : Expresses (X.comparison e (s.b x)).val
      (fun j => X.castB _ (s.b x j)) (fun j => X.period _ (e j)) :=
    ⟨(cal.displays e (s.b x) _).mpr rfl⟩
  suffices h : (frame ho J he s).view x (e j) = ((X.comparison e (s.b x))⁻¹).val.col j from
    congrFun h i
  apply (readout_bijective ((frame ho J he s).b x)).injective
  refine ((frame ho J he s).is_view x (e j)).trans ?_
  rw [readout_apply]
  exact hp.inv.eq j

include ho in
private lemma on_sheet (s : X.Sheet n (incl J he)) (e : X.Frame n)
    (cal : PeriodTest X) (A : SchFT B.R) [Smooth A.π] [IsProjective A.π]
    (h : X.cell = single A) :
    Continuous (fun x : U => (X.comparison e (s.b x)).val) := by
  let R := frame ho J he s
  have c : Continuous (fun x : U => ((X.comparison e (s.b x))⁻¹).val) := by
    apply continuous_pi_iff.mpr
    intro i
    apply continuous_pi_iff.mpr
    intro j
    have a : ContinuousOn (fun y => R.view y (e j)) U :=
      fun x hx => (analytic A X.d h cal.finite R x hx _).continuousAt.continuousWithinAt
    exact (continuous_pi_iff.mp a.domRestrict i).congr (fun x => value ho J he s e cal x i j)
  have b : Continuous (fun x : U => ((X.comparison e (s.b x))⁻¹).val⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (continuousAt_matrix_inv _ (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ ((X.comparison e (s.b x))⁻¹).det_ne_zero)).comp c.continuousAt
  simpa only [← Matrix.coe_units_inv, inv_inv] using b

public theorem continuous_patch (X : CohomologyFamily B) (cal : PeriodTest X)
    (A : SchFT B.R) [Smooth A.π] [IsProjective A.π] (h : X.cell = single A)
    (e : X.Frame n) (s : X.Patch n U) :
    ContinuousOn (fun x => ((s.comparisonFamily e).comparison x).val) U := by
  classical
  let j (x : ι → ℂ) := if h : x ∈ U then s.inc ⟨x,h⟩ else B.rationalPoint
  have ej : ∀ x ∈ U, (j x).val = x := fun x hx => by simp only [j, dite_eq_left hx]; rfl
  have i : incl j ej = s.inc := ContinuousMap.ext fun x => by
    change j x = _
    rw [show j x = _ from dite_eq_left x.property]
  have c : ∀ (w : X.Sheet n s.inc), Continuous (fun x => (X.comparison e (w.b x)).val) := by
    rw [← i]
    intro w
    exact on_sheet s.isOpen j ej w e cal A h
  exact continuousOn_iff_continuous_domRestrict.mpr <| (c s.sheet).congr fun x =>
    congrArg Units.val (s.comparisonFamily_comparison e x).symm

end JSP1045.Prym
#print axioms JSP1045.Prym.continuous_patch
