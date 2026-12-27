/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/
  OAI/NumberTheory/Transcendence/PeriodRelations/Reconstruction/Line/Graph/Comparison.lean
Changes for JSP1045. Ordinary imports and separate Direct namespaces.
Only the scheme-theoretic stabilizer comparison is retained.
The subsequent period certificates play no role for the detector.
-/

import OAI.NumberTheory.Transcendence.Groups.Group.Model
import OAI.NumberTheory.Transcendence.Geo.Proj.Vector
import OAI.NumberTheory.Transcendence.Groups.Group.GeneralLinearCoordinates
import OAI.NumberTheory.Transcendence.Groups.Affine.CartierEquation

namespace OAI.NumberTheory.Transcendence.GeometricPeriods.Direct.Line.Graph
open Matrix Groups
open _root_.AlgebraicGeometry.PSpace

noncomputable section
variable {K : Type} [Field K]
variable {n : Type} [DecidableEq n] [Fintype n]

section

variable {A : Type} [CommRing A]

/-- The homogeneous coordinates w. -/
abbrev bar {ι : Type} (w : ι → K) (A : Type) [CommRing A] [Algebra K A] : ι → A :=
  algebraMap K A ∘ w

variable [Algebra K A] (e : TensorExpr) (v w : e.idx n → K)

/-- The homogeneous coordinates B(g)v. -/
abbrev vec (g : GL n A) : e.idx n → A :=
  (e.eval g).val *ᵥ bar v A

def wedge (g : GL n A) (ij : e.idx n × e.idx n) : A :=
  bar w A ij.1 * vec e v g ij.2 - bar w A ij.2 * vec e v g ij.1

/-- Polynomials expressing the two-by-two minors. -/
def Equations (p : e.idx n × e.idx n → MvPolynomial (Bool × n × n) K) : Prop :=
  ∀ {A : Type} [CommRing A] [Algebra K A] (g : GL n A) (ij),
    MvPolynomial.aeval (glEntries g) (p ij) = wedge e v w g ij

variable [Algebra K ℂ]

/-- The projective comparison cuts out S. -/
structure Cuts (S : Set (GL n ℂ)) : Prop where
  exists_equations : ∃ p, Equations e v w p
  generates (p) : Equations e v w p →
    GLRelations K Set.univ ⊔ Ideal.span (Set.range p) = GLRelations K S
  points {A : Type} [CommRing A] [Algebra K A] (g : GL n A) :
    Unimod (bar w A) ∧ Unimod (vec e v g) ∧
    (g ∈ modelPoints K S A ↔ ∀ ij, wedge e v w g ij = 0) ∧
    (g ∈ modelPoints K S A ↔ ∃ u : Aˣ, u • bar w A = vec e v g)

end

variable {A : Type} [CommRing A] [Algebra K A]
variable {e : TensorExpr} {v w : e.idx n → K}

lemma unimod_bar (A : Type) [CommRing A] [Algebra K A] (hv : v ≠ 0) :
    Unimod (bar v A) := Unimod.map (by simpa [unimod_iff, funext_iff] using hv) _

/-- GL transforms unimodular coordinates to unimodular coordinates. -/
lemma unimod_gl {x : n → A} (hx : Unimod x) (g : GL n A) :
    Unimod (g • x) := by
  -- compare Geo.Proj.RelMat
  rw [← inv_smul_smul g x] at hx
  refine top_unique ?_
  rw [← hx]
  apply Ideal.span_le.mpr
  rintro _ ⟨j, rfl⟩
  apply Ideal.sum_mem
  exact fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

lemma unimod_vec (hv : v ≠ 0) (g : GL n A) : Unimod (vec e v g) :=
  unimod_gl (unimod_bar A hv) (e.eval g)

def Same (e : TensorExpr) (v w : e.idx n → K) (g : GL n A) : Prop :=
  ∃ u : Aˣ, u • bar w A = e.eval g • bar v A

lemma same_heap {g h j : GL n A} (hg : Same e v w g) (hh : Same e v w h) (hj : Same e v w j) :
    Same e v w (g*h⁻¹*j) := by
  obtain ⟨a, ha⟩ := hg
  obtain ⟨b, hb⟩ := hh
  obtain ⟨c, hc⟩ := hj
  rw [← eq_inv_smul_iff] at hb
  use c * (b⁻¹ * a)
  rw [map_mul, map_mul, map_inv, mul_smul, mul_smul, mul_smul, mul_smul, ha, ← hc, hb,
    smul_comm (e.eval h)⁻¹ c _, smul_comm (e.eval h)⁻¹ (b⁻¹) _, inv_smul_smul,
    smul_comm (e.eval g) c _, smul_comm (e.eval g) (b⁻¹) _]

lemma wedge_iff (hv : v ≠ 0) (hw : w ≠ 0) (g : GL n A) :
    (∀ ij, wedge e v w g ij = 0) ↔ Same e v w g := by
  simp only [Prod.forall, wedge, sub_eq_zero]
  rw [← ofVec_eq_iff_cross (unimod_bar A hw) (unimod_vec hv g), ofVec_eq_iff]
  rfl

lemma same_iff_mem_span (hv : v ≠ 0) (g : GL n A) :
    Same e v w g ↔ vec e v g ∈ A ∙ bar w A := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨u, h⟩
    exact ⟨u.val, h⟩
  · rintro ⟨r, h⟩
    exact ⟨((unimod_vec hv g).isUnit_factor (w := bar w A) r (congrFun h.symm)).unit, h⟩

lemma map_wedge {B : Type} [CommRing B] [Algebra K B] (f : A →ₐ[K] B) (g : GL n A) (ij) :
    f (wedge e v w g ij) = wedge e v w (GeneralLinearGroup.map f.toRingHom g) ij := by
  have m (i) : f (vec e v g i) = vec e v (GeneralLinearGroup.map f.toRingHom g) i := by
    unfold vec
    rw [← TensorExpr.map_eval]
    refine (f.toRingHom.map_mulVec (e.eval g).val (bar v A) i).trans ?_
    rw [show f.toRingHom ∘ bar v A = bar v B from funext fun _ => f.commutes _]
    rfl
  have m' (i) : f (bar w A i) = bar w B i := f.commutes _
  simp only [wedge, map_sub, map_mul, m, m']

variable [Algebra K ℂ]

lemma exists_equations (e : TensorExpr) (v w : e.idx n → K) : ∃ p, Equations e v w p := by
  choose p hp using fun ij => modelCoords.surjective_subst K Set.univ
    (wedge e v w (modelCoords.gl K Set.univ) ij)
  refine ⟨p, ?_⟩
  intro A _ _ g ij
  let x : modelPoints K (Set.univ : Set (GL n ℂ)) A :=
    ⟨g, by rw [modelPoints_univ K n (algebraMap K ℂ).injective]; trivial⟩
  change MvPolynomial.aeval (glEntries x.1) _ = _
  rw [← modelPoints.eval_subst, hp, map_wedge, modelPoints.eval_gl]

open Cartier TestPoint

variable (hv : v ≠ 0) (hw : w ≠ 0)
variable {p : e.idx n × e.idx n → MvPolynomial (Bool × n × n) K}

include hv hw

lemma test (he : Equations e v w p) (g : GL n A) :
    GLRelations K (Set.univ : Set (GL n ℂ)) ⊔ Ideal.span (Set.range p)
       ≤ RingHom.ker (MvPolynomial.aeval (glEntries g)) ↔ Same e v w g := by
  have h : GLRelations K (Set.univ : Set (GL n ℂ))
      ≤ RingHom.ker (MvPolynomial.aeval (glEntries g)) := by
    change g ∈ modelPoints K Set.univ A
    rw [modelPoints_univ K n (algebraMap K ℂ).injective]
    trivial
  rw [sup_le_iff, and_iff_right h, Ideal.span_le, Set.range_subset_iff, ← wedge_iff hv hw]
  simp only [SetLike.mem_coe, RingHom.mem_ker, he g]

lemma solves [Algebra ℂ A] [IsScalarTower K ℂ A] (he : Equations e v w p)
    (x : TestPoint (GL n ℂ) A) :
    x.Solves ((GLRelations K Set.univ ⊔ Ideal.span (Set.range p)).map (glAEval K n)) ↔
      Same e v w x.gl := by
  rw [TestPoint.Solves, Ideal.map_le_iff_le_comap, ← test hv hw he]

  have eq (f) : glAEval K n f = glEval n (MvPolynomial.map (algebraMap K ℂ) f) := by
    apply Subtype.ext
    funext g
    rw [glAEval_apply, glEval_apply, MvPolynomial.aeval_map_algebraMap]
  simp only [SetLike.le_def, Ideal.mem_comap, RingHom.mem_ker, eq,
    hom_glEval, MvPolynomial.aeval_map_algebraMap]

/-- From the comparison on complex points to ideal and functor-of-points comparisons. -/
theorem cuts {S : Set (GL n ℂ)}
    (h : ∀ g, g ∈ S ↔ vec e v g ∈ ℂ ∙ bar w ℂ) :
    Cuts e v w S := by
  have ideal (p) (he : Equations e v w p) :
      GLRelations K Set.univ ⊔ Ideal.span (Set.range p) = GLRelations K S := by
    apply eq_GLRelations_of_heap le_sup_left
    · constructor
      intro A _ _ x y z
      let := Algebra.compHom A (algebraMap K ℂ)
      have : IsScalarTower K ℂ A := IsScalarTower.of_algebraMap_eq' rfl
      simp only [solves hv hw he, gl_mul, gl_inv]
      exact same_heap
    · ext g
      rw [← solves_of_complex, solves hv hw he, gl_of_complex, same_iff_mem_span hv, h]
  refine ⟨exists_equations e v w, ideal, ?_⟩
  intro A _ _ g
  obtain ⟨p, hp⟩ := exists_equations e v w
  have t := test hv hw hp g
  rw [ideal _ hp] at t
  exact ⟨unimod_bar A hw, unimod_vec hv g, t.trans (wedge_iff hv hw g).symm, t⟩

end

end OAI.NumberTheory.Transcendence.GeometricPeriods.Direct.Line.Graph
