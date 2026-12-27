/-
SPDX-License-Identifier: Apache-2.0
The square-zero lifting argument is adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Tangent/Coordinate.lean
Changes for JSP1045. Use an independent invertible multiplier in place
of adjoining a root of the time parameter.
-/
import JSP1045.PrymBankPath
import OAI.AlgebraicGeometry.ZilberPink.Tangent.Coordinate
import OAI.NumberTheory.Transcendence.Geo.Smooth.RingBasic

noncomputable section
set_option maxHeartbeats 200000
namespace JSP1045.Prym.UnitAxis
open OAI.AlgebraicGeometry.ZilberPink Tangent
open Polynomial
variable (A : Type) [CommRing A]

abbrev R := Localization.Away (X : A[X])
abbrev poly : A[X] →+* R A := algebraMap _ _
abbrev base : A →+* R A := (poly A).comp Polynomial.C
abbrev v : R A := poly A X
lemma unit : IsUnit (v A) := IsLocalization.Away.algebraMap_isUnit _

variable {A} {B : Type} [CommRing B] (f : A →+* B) {u : B} (h : IsUnit u)

def plug (h : IsUnit u) : R A →+* B :=
  IsLocalization.Away.lift X (g := eval₂RingHom f u) (by simpa using h)

include h
lemma read_base (x : A) : plug f h (base A x) = f x := by
  unfold plug base poly
  rw [RingHom.comp_apply,IsLocalization.Away.lift_eq]
  simp

lemma read_v : plug f h (v A) = u := by
  unfold plug v poly
  rw [IsLocalization.Away.lift_eq]
  simp
omit h

lemma ext {f g : R A →+* B} (b : ∀ x, f (base A x) = g (base A x))
    (e : f (v A) = g (v A)) : f = g :=
  IsLocalization.ringHom_ext (Submonoid.powers (X : A[X])) (Polynomial.ringHom_ext b e)

variable [Algebra ℚ A] {t : A}

abbrev time (t : A) := base A t * v A

theorem clear (ht : Clear t) : Clear (time t) := by
  have := ht.smooth
  have : Algebra.Smooth A A[X] := .mk
  have fs : Algebra.Smooth ℚ A[X] := .comp ℚ A A[X]
  have sm : Algebra.Smooth ℚ (R A) := .comp ℚ A[X] (R A)
  let := (axis (time t)).toAlgebra
  change Algebra.Smooth ℚ[X] (R A)
  constructor
  · change (axis (time t)).FormallySmooth
    refine .of_lift ?_
    intro S _ p surj sq r hr
    let := (r.comp Polynomial.C).toAlgebra
    obtain ⟨j,hj,-⟩ := (RingHom.smooth_algebraMap.mpr sm).formallySmooth.lift
      surj ⟨2,sq⟩ (a := RingHom.id _) (r := algebraMap ℚ S) (Subsingleton.elim ..)
    have hv : p (r X) = time t := (RingHom.congr_fun hr X).trans (axis_X _)
    let w := (unit A).unit
    have hw : p (j (w⁻¹).val) = (w⁻¹).val := RingHom.congr_fun hj _
    obtain ⟨g,hg,eq⟩ := ht.lift surj sq (base A) (r X * j (w⁻¹).val) (by
      rw [map_mul,hv,hw]
      rw [time,mul_assoc,show v A * (w⁻¹).val = 1 from w.mul_inv,mul_one])
    refine ⟨plug g ((unit A).map j),ext ?_ ?_,axis_ext ?_⟩
    · intro a
      rw [RingHom.comp_apply,read_base,RingHom.id_apply]
      exact RingHom.congr_fun hg _
    · rw [RingHom.comp_apply,read_v]
      exact RingHom.congr_fun hj _
    rw [RingHom.comp_apply,axis_X,time,map_mul,read_base,read_v,eq,mul_assoc,
      ← map_mul,show (w⁻¹).val * v A = 1 from w.inv_mul,map_one,mul_one]
  · have := IsScalarTower.of_algebraMap_eq' (R := ℚ) (S := ℚ[X]) (A := R A)
      (Subsingleton.elim ..)
    apply Algebra.FinitePresentation.of_finiteType.mp
    exact Algebra.FiniteType.of_restrictScalars_finiteType ℚ _ _

end JSP1045.Prym.UnitAxis
#print axioms JSP1045.Prym.UnitAxis.clear
