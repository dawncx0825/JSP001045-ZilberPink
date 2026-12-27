/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/
OAI/NumberTheory/Transcendence/PeriodBounds/GeometricFamilies/LogBundle/Filtration.lean
Changes for JSP1045. Specialize to cells on smooth affine parameter spaces.
-/
import JSP1045.MarkLogEnter

noncomputable section
namespace JSP1045.BettiFrame.LogModel
open OAI.NumberTheory.Transcendence
open AlgebraicGeometry CategoryTheory Module Cell Geo Function Groups Matrix
open PeriodBounds.GeometricFamilies

attribute [local irreducible] coh cohNat Cx.Hom.H
  DiffSpace.derived DiffSpace.derivedF DiffSpace.incF

variable {A : Type} [CommRing A] {n : Type} [DecidableEq n] [Fintype n]
variable {Z : Cell (SchFT A)} {i : ℤ} {X : Cell (SNC A)}
  (e : Z ≅ inside X)
  {t : A →+* ℂ} {b : Basis n ℚ (Z.HB (Sp.pt t) ℚ i)}
  {d : Basis n A (Z.HN i)} {P : GL n ℂ}

lemma period_coords (per : FitsPeriod _ b d P) (v : n → A) :
    PeriodBounds.GeometricFamilies.betti b (P.val *ᵥ (t ∘ v)) = Z.periodN t i (d.equivFun.symm v) := by
  rw [Basis.equivFun_symm_apply, map_sum]
  simp_rw [LinearMap.map_smulₛₗ]
  exact (per.expresses.mulVec _).symm

omit [DecidableEq n] in
def place (d : Basis n A (Z.HN i)) (M : Matrix n n A) : (n → A) →ₗ[A] Z.HN i :=
  d.equivFun.symm.toLinearMap ∘ₗ M.mulVecLin

-- Cf. IteratedPeriods.DeRhamBundles
lemma represents [Algebra ℚ A] [IsRegularRing A] (s : FilteredBundle X)
    (d : Basis n A (Z.HN i)) (p : ℤ) :
    ∃ M : Matrix n n A, IsIdempotentElem M ∧ blade X e i p = (place d M).range := by
  let f := enter X e i ∘ₗ inc X p i
  obtain ⟨g, hg⟩ := blade_split e i p s
  have h (x) : g (f x) = x := LinearMap.congr_fun hg x
  let l := d.equivFun
  let q := l.toLinearMap ∘ₗ f ∘ₗ g ∘ₗ l.symm.toLinearMap
  have k (x) : l.symm (q x) = f (g (l.symm x)) := l.symm_apply_apply _
  have qq : q ∘ₗ q = q := by
    refine LinearMap.ext fun x => l.symm.injective ?_
    rw [LinearMap.comp_apply, k, k, h]
  refine ⟨LinearMap.toMatrix' q, ?_, ?_⟩
  · unfold IsIdempotentElem
    rw [← LinearMap.toMatrix'_comp, qq]
  · have m : (LinearMap.toMatrix' q).mulVecLin = q := Matrix.toLin'_toMatrix' _
    rw [place, m]
    change f.range = _
    ext y
    change (∃ x, f x = y) ↔ ∃ x, l.symm (q x) = y
    simp_rw [k]
    exact ((LeftInverse.surjective h).comp l.symm.surjective).exists


lemma image_span [HBFinite] (per : FitsPeriod _ b d P)
    (M : Matrix n n A) :
    ((place d M).range.spanMap (Z.periodN t i)).comap
      (PeriodBounds.GeometricFamilies.betti b) = (P.val * M.map t).mulVecLin.range := by
  rw [span_range _ (PeriodBounds.GeometricFamilies.betti b ∘ₗ (P.val * M.map t).mulVecLin) (vecBC t)]
  · rw [LinearMap.range_comp]
    exact Submodule.comap_map_eq_of_injective
      (cast_basis b).bijective_linearCombination.injective _
  · intro v
    change PeriodBounds.GeometricFamilies.betti b ((P.val * M.map t) *ᵥ _) = _
    rw [← mulVec_mulVec, ← show t ∘ (M *ᵥ v) = _ from funext (t.map_mulVec M v), period_coords per]
    rfl

end JSP1045.BettiFrame.LogModel
#print axioms JSP1045.BettiFrame.LogModel.represents
