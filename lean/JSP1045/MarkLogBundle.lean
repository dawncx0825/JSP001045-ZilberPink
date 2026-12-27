/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/
OAI/NumberTheory/Transcendence/PeriodSystems/FilteredComparison/BaseChange.lean
Changes for JSP1045. Specialize to cells on smooth affine parameter spaces.
-/
import JSP1045.MarkLogFlat

noncomputable section
namespace JSP1045.BettiFrame.LogModel
open OAI.NumberTheory.Transcendence
open AlgebraicGeometry CategoryTheory Geo PeriodBounds.MarkedSystems

variable [Mixed] [LogFam.EvalFacts] {H : Hall} (X : Cell (SNC H.A))

attribute [local instance] Cx.ScalarF.comp'
attribute [local irreducible] Cell.coh Cell.cohNat Cx.Hom.H
  DiffSpace.derived DiffSpace.derivedF DiffSpace.incF

lemma inc_injective {K : Type} [Field K] (s : K →+* ℂ)
    (Y : Cell (SNC K)) (i p : ℤ) : Function.Injective (inc Y p i) :=
  Y.injective_cohNat_Loginc s i p

attribute [local instance] Ideal.Quotient.field

theorem filtered : FilteredBundle X := by
  have := IsRegularRing.of_smooth H.E H.A
  have bc {B : Type} [CommRing B] [IsRegularRing B] (t : H.A →+* B) (i : ℤ) :
      IsBC t ((base X t).H i) :=
    (rbc X t).isBC i (.inr (fun j _ => log_flat X j))
  have proj (i) : Module.Projective H.A (LH X i) := by
    have : Module.Finite H.A (LH X i) := (finite X).finite i
    have := log_flat X i
    have := Module.finitePresentation_of_finite H.A (LH X i)
    exact Module.Flat.projective_of_finitePresentation
  have at_split (p i) (h : split (inc X p i)) : Module.Flat H.A (FH X p i) := by
    obtain ⟨g, hg⟩ := h
    have := proj i
    have := Module.Projective.of_split (inc X p i) g hg
    infer_instance
  suffices h : ∀ p i, split (inc X p i) from
    ⟨(finite X).finite, proj, bc, h,
      fun t p i => bc_step X t p i (fun j _ => at_split p j (h p j)), cut_square X⟩
  intro p i
  have fin : (X.coh (LogF H.A p)).IsHFinite H.A :=
    Cell.isHFinite_coh _ X (fun _ => finite_app _ (.cut p))
  obtain ⟨m, hm⟩ := fin.above
  induction i using (measure fun i => (m+1-i).toNat).wf.induction with
  | h i ih =>
    by_cases hi : m < i
    · have : Subsingleton (FH X p i) := hm i hi
      exact ⟨0, LinearMap.ext fun _ => Subsingleton.elim ..⟩
    have cut (j) (hj : i < j) : Module.Flat H.A (FH X p j) :=
      at_split p j (ih _ (show (m+1-j).toNat < (m+1-i).toNat by omega))
    have : Module.Finite H.A (FH X p i) := fin.finite i
    have := proj i
    apply split_of_good
    intro I _
    let t := Ideal.Quotient.mk I
    refine test_projective _ (inc (outer X t) p i) (bc_step _ t p i cut)
      (bc t i) (cut_square X t p i) ?_

    have : Module.Finite H.E (H.A ⧸ I) := finite_of_finite_type_of_isJacobsonRing H.E _
    let σ : H.A ⧸ I →ₐ[H.E] ℂ := IsAlgClosed.lift
    exact inc_injective σ.toRingHom (outer X t) i p

end JSP1045.BettiFrame.LogModel
#print axioms JSP1045.BettiFrame.LogModel.filtered
