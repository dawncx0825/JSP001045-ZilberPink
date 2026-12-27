/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/
OAI/NumberTheory/Transcendence/IteratedPeriods/LogForms/{Filtration,Comparison}.lean
  and PeriodSystems/FilteredComparison/{Bundle,BaseChange}.lean
Changes for JSP1045. Specialize to cells on smooth affine parameter spaces.
-/
import OAI.NumberTheory.Transcendence.LinearAlgebra.SpanMap
import OAI.NumberTheory.Transcendence.Geo.Cx.RBCExact
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.TensorProduct.Quotient

noncomputable section
namespace JSP1045.BettiFrame.LogModel
open OAI.NumberTheory.Transcendence
open CategoryTheory
section

variable {A B : Type} [CommRing A] [CommRing B]
  {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

def split (f : M →ₗ[A] N) : Prop :=
  ∃ g : N →ₗ[A] M, g ∘ₗ f = LinearMap.id

lemma split.flat {f : M →ₗ[A] N} (h : split f)
    [Module.Free A N] : Module.Flat A M := by
  obtain ⟨g,hg⟩ := h
  have := Module.Projective.of_split f g hg
  infer_instance

/-! ### Criterion by testing at maximal ideals -/

def splits (f : M →ₗ[A] N) : Ideal A where
  carrier := {r | ∃ g : N →ₗ[A] M, g ∘ₗ f = r • LinearMap.id}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨g,hg⟩ ⟨h,hh⟩
    exact ⟨g+h, by rw [LinearMap.add_comp, hg, hh, add_smul]⟩
  smul_mem' := by
    rintro a _ ⟨g,hg⟩
    exact ⟨a • g, by rw [LinearMap.smul_comp, hg, smul_assoc]⟩

lemma split_of_good (f : M →ₗ[A] N)
    (good : ∀ (I : Ideal A) [I.IsMaximal], ¬ splits f ≤ I) : split f := by
  have h : splits f = ⊤ := by
    by_contra hn
    obtain ⟨I,hI,h⟩ := Ideal.exists_le_maximal _ hn
    exact good I h
  obtain ⟨g,hg⟩ := (show (1 : A) ∈ splits f by simp [h])
  exact ⟨g, by rwa [one_smul] at hg⟩

open Polynomial

lemma splits_not_le {I : Ideal A} [I.IsMaximal]
    [Module.Finite A M]
    (f : M →ₗ[A] N) (g : N →ₗ[A] M)
    (err : ∀ x, x - g (f x) ∈ I • (⊤ : Submodule A M)) :
    ¬ splits f ≤ I := by
  intro bad
  let e : Module.End A M := LinearMap.id - g ∘ₗ f
  have he : e.range ≤ I • (⊤ : Submodule A M) := by
    rintro _ ⟨x,rfl⟩
    exact err x
  obtain ⟨p,hp,_,cp,zp⟩ :=
    LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero
      A e I he
  have ev : p.eval 1 - 1 ∈ I := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree]
    simp only [one_pow, mul_one, add_sub_cancel_right]
    refine I.sum_mem fun i hi => ?_
    rw [Finset.mem_range] at hi
    exact Ideal.pow_le_self (by omega) (cp i)
  have div : X - C (1 : A) ∣ p - C (p.eval 1) :=
    dvd_iff_isRoot.mpr (by simp [IsRoot])
  obtain ⟨q,eq⟩ := div
  rw [mul_comm] at eq
  have e' := congrArg (aeval e) eq
  rw [map_sub, zp, aeval_C, map_mul, map_sub, aeval_X, aeval_C, map_one] at e'
  have egf : e - 1 = -(g ∘ₗ f) := by
    exact sub_sub_cancel_left _ _
  rw [egf, mul_neg, zero_sub, neg_inj] at e'
  have good : p.eval 1 ∈ splits f := ⟨(aeval e q) ∘ₗ g, e'.symm⟩
  apply Ideal.IsMaximal.ne_top (by infer_instance : I.IsMaximal)
  apply Ideal.eq_top_of_isUnit_mem _ _ isUnit_one
  simpa using I.sub_mem (bad good) ev

open TensorProduct
attribute [local instance] Ideal.Quotient.field
variable {t : A →+* B}
  {M' N' : Type} [AddCommGroup M'] [Module B M']
  [AddCommGroup N'] [Module B N']


-- SpanMap.range with ring coefficients, as in Coh.
lemma span_range (f : M →ₗ[A] N) (f' : M' →ₗ[B] N')
    {u : M → M'} (bu : IsBC t u)
    (v : N →ₛₗ[t] N')
    (sq : ∀ x, f' (u x) = v (f x)) :
    f.range.spanMap v = f'.range := by
  have bc : IsBC t bu.linearMap := bu
  rw [← Submodule.map_top,
    Submodule.spanMap_map (f := bu.linearMap) sq, bc.spanMap_top, Submodule.map_top]

-- Coefficient vectors.
variable {n : Type} [Fintype n]

lemma vecBC (t : A →+* B) : IsBC t (fun v : n → A => t ∘ v) :=
  IsBC.pi fun _ => IsBC.ringHom t


variable {A : Type} [CommRing A]
end

variable {A : Type} [CommRing A]
attribute [local instance] Ideal.Quotient.field

open TensorProduct in
lemma test_projective {I : Ideal A} [I.IsMaximal]
    {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module A M] [Module A N]
    {M' N' : Type} [AddCommGroup M'] [Module (A ⧸ I) M']
    [AddCommGroup N'] [Module (A ⧸ I) N']
    [Module.Finite A M] [Module.Projective A N]
    (f : M →ₗ[A] N) (f' : M' →ₗ[A ⧸ I] N')
    {u : M → M'} (bu : IsBC (Ideal.Quotient.mk I) u)
    {v : N → N'} (bv : IsBC (Ideal.Quotient.mk I) v)
    (sq : ∀ x, v (f x) = f' (u x))
    (inj : Function.Injective f') :
    ¬ splits f ≤ I := by
  obtain ⟨g', hg'⟩ := f'.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let a := g'.comp bv.linearMap
  let := Module.compHom M' (Ideal.Quotient.mk I)
  let b : M →ₗ[A] M' :=
    { bu.linearMap with map_smul' := bu.map_smul }
  let c : N →ₗ[A] M' :=
    { a with map_smul' := a.map_smulₛₗ }
  obtain ⟨g, hg⟩ := Module.projective_lifting_property b c
    (bu.surjective Ideal.Quotient.mk_surjective)
  refine splits_not_le f g fun x => ?_
  have z : u (x - g (f x)) = 0 := by
    change b _ = 0
    rw [map_sub, ← LinearMap.comp_apply, hg, sub_eq_zero]
    change u x = g' (v (f x))
    rw [sq, ← LinearMap.comp_apply, hg', LinearMap.id_apply]
  change IsBC (algebraMap A (A ⧸ I)) u at bu
  rw [← Submodule.Quotient.mk_eq_zero]
  apply (quotTensorEquivQuotSMul M I).symm.injective
  apply bu.equiv.injective
  rw [map_zero, map_zero, quotTensorEquivQuotSMul_symm_mk, bu.equiv_apply, z]

end JSP1045.BettiFrame.LogModel
#print axioms JSP1045.BettiFrame.LogModel.test_projective
