/-
SPDX-License-Identifier: Apache-2.0
The embedding of a fixed integral tensor adapts Purity.dyad_fixes from
OpenAI/math (OpenAI and contributors), Pink/PurityGrowth.lean.
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Pink/PurityGrowth.lean
Changes for JSP1045. One triangular Frobenius witness replaces the
reductive-group hypothesis and no rationality of the splitting is needed.
-/
import JSP1045.MarkTriangular
import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.WeightCondition
import OAI.AlgebraicGeometry.ZilberPink.Period.TensorPanels
import OAI.NumberTheory.Transcendence.Arith.Local.StdEmb
import Mathlib.LinearAlgebra.Matrix.Block

noncomputable section
namespace JSP1045.FrobWeight

open Matrix
open OAI.NumberTheory.Transcendence Groups PeriodBounds FlagInterpolation Arith.Local
open OAI.AlgebraicGeometry.ZilberPink Period

variable {n : Type} [Fintype n] [DecidableEq n] {w : n → ℤ} {C F : GL n ℂ}

lemma filtered_eval (b : C.val.BlockTriangular w) (e : TensorExpr) :
    (e.eval C).val.BlockTriangular (wt e w) := by
  induction e with
  | x => exact b
  | one => exact fun _ _ h => (lt_irrefl (0 : ℤ) h).elim
  | plus e f h k =>
    intro i j
    change (Sum _ _) at i j
    rcases i with i|i <;> rcases j with j|j <;> intro lt
    · exact h lt
    · rfl
    · rfl
    · exact k lt
  | tens e f h k =>
    intro i j lt
    change wt e w j.1 + wt f w j.2 < wt e w i.1 + wt f w i.2 at lt
    change (e.eval C).val i.1 j.1 * (f.eval C).val i.2 j.2 = 0
    by_cases hi : wt e w j.1 < wt e w i.1
    · exact mul_eq_zero_of_left (h hi) _
    · exact mul_eq_zero_of_right _ (k (by omega))
  | dual e h =>
    let := (e.eval C).invertible
    intro i j lt
    change -wt e w j < -wt e w i at lt
    change ((e.eval C)⁻¹).val j i = 0
    rw [GeneralLinearGroup.coe_inv]
    exact blockTriangular_inv_of_blockTriangular h (neg_lt_neg_iff.mp lt)

/-- A filtered basis in which one automorphism is upper triangular
with the Weil absolute value on each weight. -/
def Adapted (w : n → ℤ) (F : GL n ℂ) : Prop :=
  ∃ (C : GL n ℂ) (t : n → ℤ) (q : ℝ), 1 < q ∧ C.val.BlockTriangular w ∧
    Upper w t (C⁻¹ * F * C).val ∧ Weil q w (C⁻¹ * F * C).val

theorem Adapted.fixed (h : Adapted w F) (e : TensorExpr)
    {x : e.idx n → ℂ} (fix : (e.eval F).val *ᵥ x = x) :
    x ∈ std (-(wt e w)) (-(0 : ℤ)) := by
  obtain ⟨C,t,q,hq,b,ht,hw⟩ := h
  obtain ⟨tri,wg⟩ := expression (ne_of_gt (zero_lt_one.trans hq)) ht hw e
  let D := e.eval C
  let y := (D⁻¹).val *ᵥ x
  have eq : D.val *ᵥ y = x := by
    rw [show y = _ from rfl,mulVec_mulVec,← Units.val_mul,mul_inv_cancel,Units.val_one,one_mulVec]
  have fy : (e.eval (C⁻¹ * F * C)).val *ᵥ y = y := by
    rw [map_mul,map_mul,map_inv,Units.val_mul,Units.val_mul,← mulVec_mulVec,← mulVec_mulVec]
    change (D⁻¹).val *ᵥ (e.eval F).val *ᵥ D.val *ᵥ y = y
    rw [eq,fix]
  rw [← eq,mem_std]
  intro i hi
  have pos : 0 < wt e w i := neg_lt_neg_iff.mp hi
  change ∑ j, D.val i j * y j = 0
  apply Finset.sum_eq_zero
  intro j _
  by_cases lt : wt e w j < wt e w i
  · exact mul_eq_zero_of_left (filtered_eval b e lt) _
  · exact mul_eq_zero_of_right _ (fixed_zero hq tri wg fy j (by omega))

abbrev embed : GL n ℚ_[2] →* GL n ℂ := GeneralLinearGroup.map (stdEmb 2)

lemma fixed_embed (e : TensorExpr) (g : GL n ℚ_[2]) (v : e.idx n → ℤ)
    (h : (e.eval g).val *ᵥ (Int.cast ∘ v) = Int.cast ∘ v) :
    (e.eval (embed g)).val *ᵥ (Int.cast ∘ v) = Int.cast ∘ v := by
  rw [embed, ← TensorExpr.map_eval]
  have c : stdEmb 2 ∘ Int.cast ∘ v = Int.cast ∘ v := funext (fun _ => map_intCast ..)
  rw [← c]
  ext i
  exact ((stdEmb 2).map_mulVec _ _ i).symm.trans (congrArg _ (congrFun h i))

variable {i : FI} {X : AffineSystem i}

theorem weight_condition (g : X.Good) (hf :
    ∀ (s : X.H.Mark) (E : IntermediateField ℚ ℂ), FiniteDimensional ℚ E →
      ∀ h : ∀ a, X.H.loc s a ∈ E, ∃ σ : ℂ ≃ₐ[E] ℂ,
      Adapted X.weight (embed (X.V.tr s s (X.H.via σ.toAlgHom.toRingHom
        (fun a => σ.commutes ⟨_, h a⟩))))) : MumfordTate.WeightCondition X := by
  intro s E fin h e v inv
  obtain ⟨σ,hσ⟩ := hf s E fin h
  rw [pan_fiber,eval_W_std (g.W s)]
  exact hσ.fixed e (fixed_embed e _ v (inv σ))

end JSP1045.FrobWeight
#print axioms JSP1045.FrobWeight.weight_condition
