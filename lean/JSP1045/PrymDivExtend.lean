/-
SPDX-License-Identifier: Apache-2.0
The change of constants in the polynomial chart is adapted from OpenAI/math,
OpenAI and contributors, PeriodBounds/ReturnBounds/LiftDegree.lean at
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/ReturnBounds/LiftDegree.lean
-/
import JSP1045.PrymDivSlide
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.PullbackComponents
import OAI.NumberTheory.Transcendence.MixedTate.BG.Ring
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Post
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! Étale changes of base may enlarge the constant field. We keep the
dimension and descend every nonvanishing condition by integrality. -/
noncomputable section
namespace JSP1045.Prym.FreeBase
open AlgebraicGeometry
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.ReturnBounds
open OAI.AlgebraicGeometry.ZilberPink Jacobi Analytic Transport

variable {S T : Hall} {α : Type} [Finite α] (B : FreeBase (hallChart S) α)
    (f : PeriodBounds.MarkedSystems.Hom T S)

private lemma iso_point (H : Hall) (x : H.Pt) : HolIsoAt Sol.pt x := by
  have : NumberField H.E := {}
  have : DiscreteTopology ((Sp H.E).pt ℂ) := Cell.discrete_sp_nf
  let e := Sol.ptEquiv (algebraMap H.E ℂ) H.A
  have i : HolIsoAt e x :=
    ⟨Sol.regAt_ptEquiv _, e.symm, Sol.regAt_ptEquiv_symm _, .of_forall e.left_inv,
      .of_forall e.right_inv⟩
  have o : IsOpen {y : (Sp H.A).pt ℂ | (Sp.map (algebraMap H.E H.A)).pt y =
      Sp.pt (algebraMap H.E ℂ)} :=
    (isOpen_discrete (Set.singleton _)).preimage (Scheme.Hom.continuous_pt _)
  exact (HolIsoAt.subtype_val (o.mem_nhds (e x).property)).comp i

lemma iso_hall (hf : f.ψ.Etale) (x : T.Pt) : HolIsoAt f.pt x := by
  have : Etale f.spec := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hf
  rw [← (iso_point S (f.pt x)).postcomp_iff f.pt.continuous.continuousAt]
  refine ((f.spec.holIsoAt_pt _).comp (iso_point T x)).congr (.of_forall fun y => ?_)
  change (Sp.map f.ψ).pt y.pt = (f.pt y).pt
  rw [Sp.map_pt,Sol.toRingHom_pt]
  rfl

lemma dim_change (hf : f.ψ.Etale) (p : (T.Pt × ℂ) × (α → ℂ)) :
    HasDim p (Nat.card (Option B.ι)) :=
  (((iso_hall f hf p.1.1).prodMap (HolIsoAt.id (x := p.1.2))).prodMap
    (HolIsoAt.id (x := p.2))).hasDim_iff.mpr (B.dim _)

open MvPolynomial
attribute [local instance] algebraMvPolynomial

lemma lift_chart {R : Type} [CommRing R] [Algebra T.E R]
    (v : B.Y.A →+* R) (hv : Aligns B.Y.H f.le v) (ev : v.Etale) :
    Charted T.E (v ∘ splice B.ξ B.t) := by
  let := (IntermediateField.inclusion f.le).toAlgebra
  have e : (algebraMap S.E T.E).Etale :=
    MixedTate.BG.et_cancel (etale_nf S.E) (by rw [← IsScalarTower.algebraMap_eq];exact etale_nf _)
  let w := MvPolynomial.map (σ := Option B.ι) (IntermediateField.inclusion f.le).toRingHom
  have ew : w.Etale :=
    RingHom.Etale.isStableUnderBaseChange S.E T.E (MvPolynomial (Option B.ι) S.E)
      (MvPolynomial (Option B.ι) T.E) e
  let c := splice B.ξ B.t
  have sq : (aeval (R := T.E) (v ∘ c)).toRingHom.comp w =
      v.comp (aeval (R := S.E) c).toRingHom := by
    apply ringHom_ext
    · intro a
      simpa [w] using (hv a).symm
    · intro i
      simp [w]
  apply MixedTate.BG.et_cancel ew
  rw [sq]
  exact etale_comp B.chart ev

lemma descend_poly {ι : Type} (p : MvPolynomial ι T.E) (hp : p ≠ 0) :
    ∃ q : MvPolynomial ι S.E, q ≠ 0 ∧ p ∣ MvPolynomial.map (IntermediateField.inclusion f.le).toRingHom q := by
  let := (IntermediateField.inclusion f.le).toAlgebra
  have : FiniteDimensional S.E T.E := .of_restrictScalars_finite ℚ _ _
  have fs : (algebraMap S.E T.E).Finite := inferInstanceAs (Module.Finite S.E T.E)
  have : Module.Finite (MvPolynomial ι S.E) (MvPolynomial ι T.E) :=
    RingHom.finite_isStableUnderBaseChange S.E T.E (MvPolynomial ι S.E) (MvPolynomial ι T.E) fs
  exact (IsIntegral.of_finite (MvPolynomial ι S.E) p).isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero hp)

end JSP1045.Prym.FreeBase
#print axioms JSP1045.Prym.FreeBase.dim_change
#print axioms JSP1045.Prym.FreeBase.lift_chart
#print axioms JSP1045.Prym.FreeBase.descend_poly
