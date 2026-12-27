/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/
OAI/NumberTheory/Transcendence/PeriodBounds/GeometricFamilies/LogBundle{,/Filtration}.lean
  and PeriodRelations/Marked/Calibration.lean
Changes for JSP1045. Specialize to cells on smooth affine parameter spaces.
-/
import JSP1045.MarkLogCut

noncomputable section
namespace JSP1045.BettiFrame.LogModel
open OAI.NumberTheory.Transcendence
open AlgebraicGeometry CategoryTheory Module Cell Geo Function
open PeriodBounds.GeometricFamilies

section
variable {A B : Type} [CommRing A] [CommRing B]
  {K L : Type} [Field K] [Field L]
  {X Y Z : Cell (SchFT A)} {i : ℤ} {n : Type}

/-! ## Fibers -/

lemma pullN_apply (f : X ⟶ Y) (w : Y.HN i) :
    pullN i f w = (pull (Geo.N A) f).H i w := rfl

lemma pullN_id (w : X.HN i) :
    pullN i (𝟙 _) w = w := by simp [pullN_apply]

lemma pullN_comp (f : X ⟶ Y) (g : Y ⟶ Z) (w : Z.HN i) :
    pullN i (f ≫ g) w = pullN i f (pullN i g w) := by simp [pullN_apply]

end

section
variable {A : Type} [CommRing A] (X : Cell (SNC A))

attribute [local implicit_reducible] SnPair.openF
attribute [local instance] Cx.ScalarF.comp'

theorem restrict_linear : (restrict X).Linear A :=
  X.cohAlong_linear _ LogOpen_linear

variable {Z : Cell (SchFT A)}

/-- From compactification to interior: log forms to ordinary de Rham,
of the cell identified with the interior cell through the iso. -/
def enter (e : Z ≅ inside X) (i : ℤ) :
    LH X i →ₗ[A] Z.HN i :=
  (pullN i e.hom).comp ((restrict X).HLinear (restrict_linear X) i)

def blade (e : Z ≅ inside X) (i p : ℤ) : Submodule A (Z.HN i) :=
  LinearMap.range ((enter X e i).comp (inc X p i))

end

attribute [local irreducible] coh cohNat Cx.Hom.H
  DiffSpace.derived DiffSpace.derivedF DiffSpace.incF

variable {A : Type} [CommRing A]
variable {X : Cell (SNC A)} {Z : Cell (SchFT A)}
variable (e : Z ≅ inside X) (i p : ℤ)

lemma enter_bijective [Algebra ℚ A] [IsRegularRing A] :
    Bijective (enter X e i) :=
  (Cx.iso_qiso (pullIso (Geo.N A) e) i).comp (qiso_restrict X i)

lemma blade_split [Algebra ℚ A] [IsRegularRing A] (h : FilteredBundle X) :
    ∃ g, g ∘ₗ (enter X e i ∘ₗ inc X p i) = LinearMap.id := by
  let q := LinearEquiv.ofBijective _ (enter_bijective e i)
  obtain ⟨k, hk⟩ := h.split p i
  exact ⟨k ∘ₗ q.symm.toLinearMap, LinearMap.ext fun x =>
    (congrArg k (q.symm_apply_apply _)).trans (LinearMap.congr_fun hk x)⟩

/-! ## Fiber formula -/

lemma compose_iso {B : Type} [CommRing B] {t : A →+* B}
    {Y : Cell (SchFT B)} {U : Cell (SchFT A)} (a : Z ≅ U)
    {v : Along Y U (Sp.map t)} (hv : v.IsCart) :
    ∃ f : Along Y Z (Sp.map t), f.IsCart ∧
      ∀ w, f.pullN i (pullN i a.hom w) = v.pullN i w := by
  refine ⟨v.rcomp a.inv, hv.rcomp a.inv, fun w => ?_⟩
  rw [Along.pullN_apply, Along.pull_rcomp, Cx.Hom.comp_H, AddMonoidHom.comp_apply,
    ← pullN_apply, ← pullN_comp, a.inv_hom_id, pullN_id, Along.pullN_apply]

lemma model_fiber {K : Type} [Field K] (t : A →+* K) :
    ∃ f : Along (inside (outer X t)) Z (Sp.map t),
      f.IsCart ∧ ∀ x, (inside (outer X t)).fromN i (f.pullN i (enter X e i x)) =
        (outer X t).fromLog i ((base X t).H i x) := by
  obtain ⟨f, hf, eq⟩ := compose_iso i e (cart X t)
  refine ⟨f, hf, fun x => ?_⟩
  exact (congrArg ((inside (outer X t)).fromN i) (eq (restrictClass X x))).trans
    (eval_log X t x)

end JSP1045.BettiFrame.LogModel
#print axioms JSP1045.BettiFrame.LogModel.model_fiber
