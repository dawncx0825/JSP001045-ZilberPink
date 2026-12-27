/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/
OAI/NumberTheory/Transcendence/PeriodBounds/GeometricFamilies/LogBundle{,/Filtration}.lean
  and PeriodRelations/Marked/Calibration.lean
Changes for JSP1045. Specialize to cells on smooth affine parameter spaces.
-/
import JSP1045.MarkLogEnter

noncomputable section
namespace JSP1045.BettiFrame.LogModel
open OAI.NumberTheory.Transcendence
open AlgebraicGeometry CategoryTheory Module Cell Geo Function
open PeriodBounds.GeometricFamilies

attribute [local irreducible] coh cohNat Cx.Hom.H
  DiffSpace.derived DiffSpace.derivedF DiffSpace.incF

variable {A : Type} [CommRing A]
variable {X : Cell (SNC A)} {Z : Cell (SchFT A)}
variable (e : Z ≅ inside X) (i : ℤ)
lemma bc_by_comm {K : Type} [CommRing K] {t : A →+* K}
    {M N P L : Type} {Q : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [AddCommGroup P] [Module K P] [AddCommGroup Q] [Module K Q]
    [AddCommGroup L] [Module K L] {a : M →ₗ[A] N} (ha : Bijective a)
    {r : M → P} (hr : IsBC t r) {d : P →ₗ[K] Q} (hd : Bijective d)
    (F : N →ₛₗ[t] L) (g : L →ₗ[K] Q) (eq : ∀ x, g (F (a x)) = d (r x)) :
    IsBC t (fun x => g (F x)) := by
  apply ((IsBC.iff_bijective_id a).mpr ha).of_comp (g ∘ₛₗ F)
  exact (((IsBC.iff_bijective_id d).mpr hd).comp hr).congr rfl fun x => (eq x).symm

lemma bc_of_model [Mixed] [Algebra ℚ A] [IsRegularRing A] {K : Type} [Field K]
    (σ : K →+* ℂ) (t : A →+* K) (Y : Cell (SNC K))
    {z : LH X i → LH Y i} (hz : IsBC t z)
    (f : Along (inside Y) Z (Sp.map t))
    (r : ∀ x, (inside Y).fromN i (f.pullN i (enter X e i x)) = Y.fromLog i (z x)) :
    IsBC t (fun x => (inside Y).fromN i (f.pullN i x)) :=
  bc_by_comm (a := enter X e i) (enter_bijective e i) hz
    (d := Y.fromLog i) (Y.bijective_fromLog σ i) (f.pullN i) ((inside Y).fromN i) r

include e

lemma bc_eval [Mixed] [Algebra ℚ A] [IsRegularRing A]
    (s : FilteredBundle X) {K : Type} [Field K] (σ : K →+* ℂ) (t : A →+* K) :
    ∃ f : Along (inside (outer X t)) Z (Sp.map t), f.IsCart ∧
      IsBC t (fun x => (inside (outer X t)).fromN i (f.pullN i x)) := by
  obtain ⟨f, c, r⟩ := model_fiber e i t
  exact ⟨f, c, bc_of_model e i σ t (outer X t) (s.bc t i) f r⟩

omit e in
lemma bc_of_eval [Mixed] {K : Type} [Field K] (σ : K →+* ℂ) (t : A →+* K)
    {u : A →+* ℂ} (h : σ.comp t = u) {Y : Cell (SchFT K)}
    {f : Along Y Z (Sp.map t)} (c : f.IsCart)
    (r : IsBC t (fun x => Y.fromN i (f.pullN i x))) :
    IsBC u (Z.periodN u i) := by
  let a := hol_pt_comp h
  let g := c.pullBEquiv ℂ i a
  refine (((IsBC.iff_bijective_id g.symm.toLinearMap).mpr g.symm.bijective).comp
    ((Y.isBC_period σ i).comp r)).congr ((RingHom.id_comp _).trans h) (fun x => ?_)
  change g.symm (Y.period σ i (Y.fromN i (f.pullN i x))) = Z.periodN u i x
  rw [g.symm_apply_eq, show ⇑g = f.pullB ℂ i a from rfl, ← period_along, periodN_field]

lemma period_base_change [Mixed] [Algebra ℚ A] [IsRegularRing A]
    (s : FilteredBundle X) (t : A →+* ℂ) :
    IsBC t (Z.periodN t i) := by
  obtain ⟨f, c, r⟩ := bc_eval e i s (.id ℂ) t
  exact bc_of_eval i (.id ℂ) t (RingHom.id_comp t) c r

end JSP1045.BettiFrame.LogModel
#print axioms JSP1045.BettiFrame.LogModel.period_base_change
