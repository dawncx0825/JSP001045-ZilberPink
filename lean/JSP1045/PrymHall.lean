/-
SPDX-License-Identifier: Apache-2.0
The localization argument adapts OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/
OAI/AlgebraicGeometry/ZilberPink/FlagGeneration/CurveDetection/PrincipalOpen.lean
Changes for JSP1045. Retain the literal ring over ℚ, with a coefficient
action through the bottom intermediate field of ℂ.
-/
module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.RationalPrincipalOpen
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedBase
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.EtaleLocalization
import Mathlib.RingTheory.TensorProduct.MvPolynomial

noncomputable section
namespace JSP1045.Prym

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems IteratedPeriods
open scoped TensorProduct
open Algebra.TensorProduct

variable {ι : Type} (B : RationalPrincipalOpen ι)
local notation "E₀" => (⊥ : IntermediateField ℚ ℂ)

public theorem geometric (F : Type) [Field F] [Algebra ℚ F] :
    IsDomain (B.R ⊗[ℚ] F) := by
  let A := MvPolynomial ι ℚ
  let e := (Algebra.TensorProduct.comm ℚ A F).toRingEquiv.trans
    (MvPolynomial.algebraTensorAlgEquiv ℚ F).toRingEquiv
  let := e.injective.isDomain _
  have inj : Function.Injective (algebraMap A (A ⊗[ℚ] F)) :=
    includeLeft_injective (S := ℚ) (algebraMap ℚ F).injective
  have := ReturnBounds.domain_away ((map_ne_zero_iff _ inj).mpr B.ne_zero)
  exact (cancelBaseChange ℚ A A B.R F).symm.injective.isDomain _

public abbrev coeff (R : Type) [CommRing R] [Algebra ℚ R] : Algebra E₀ R :=
  ((algebraMap ℚ R).comp (IntermediateField.botEquiv ℚ ℂ).toRingEquiv.toRingHom).toAlgebra

public lemma coeff_smooth (R : Type) [CommRing R] [Algebra ℚ R] [Algebra.Smooth ℚ R] :
    let := coeff R
    Algebra.Smooth E₀ R := by
  let := coeff R
  let := coeff ℚ
  let e : E₀ ≃ₐ[E₀] ℚ :=
    { (IntermediateField.botEquiv ℚ ℂ).toRingEquiv with
      commutes' := fun _ => rfl }
  have : Algebra.Smooth E₀ E₀ := {}
  have := Algebra.Smooth.of_equiv e
  have : IsScalarTower E₀ ℚ R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact .comp E₀ ℚ R

variable (A : Type) [CommRing A] [Algebra ℚ A]
  (geo : ∀ (F : Type), ∀ [Field F] [Algebra ℚ F], IsDomain (A ⊗[ℚ] F))

include geo in
public lemma coeff_geo (F : Type) [Field F] [Algebra E₀ F] :
    let := coeff A
    IsDomain (A ⊗[E₀] F) := by
  let := coeff A
  let : Algebra ℚ F := ((algebraMap E₀ F).comp (algebraMap ℚ E₀)).toAlgebra
  have t : TensorProduct.CompatibleSMul ℚ E₀ A F :=
    TensorProduct.CompatibleSMul.of_algebraMap_surjective A F
      (IntermediateField.botEquiv ℚ ℂ).symm.surjective
  have := geo F
  exact (equivOfCompatibleSMul ℚ E₀ ℚ A F).injective.isDomain _

public abbrev held [Algebra.Smooth ℚ A] (x : A →+* ℂ) : Hall where
  E := ⊥
  A := A
  alg := coeff A
  smooth := coeff_smooth A
  geometric := coeff_geo A geo
  a := by
    let := coeff A
    refine ⟨x, fun z => ?_⟩
    obtain ⟨q,rfl⟩ := (IntermediateField.botEquiv ℚ ℂ).symm.surjective z
    change x (algebraMap ℚ A ((IntermediateField.botEquiv ℚ ℂ)
      ((IntermediateField.botEquiv ℚ ℂ).symm q))) = algebraMap ℚ ℂ q
    rw [AlgEquiv.apply_symm_apply, RingHom.map_rat_algebraMap]

public abbrev rationalHall [Finite ι] : Hall := by
  have : Algebra.Smooth ℚ (MvPolynomial ι ℚ) := {}
  have : Algebra.Smooth (MvPolynomial ι ℚ) B.R := .of_isLocalization_Away B.poly
  have : Algebra.Smooth ℚ B.R := .comp ℚ (MvPolynomial ι ℚ) _
  exact held B.R (geometric B) (B.evaluate B.rationalPoint)

end JSP1045.Prym
#print axioms JSP1045.Prym.rationalHall
