import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Localization.FractionRing

/-! Generic coefficients with the geometric parameters left free.
Only elements from the coefficient ring need be inverted, so every
specialization injective on coefficients lifts to this ring. -/
noncomputable section
set_option maxHeartbeats 105000
namespace JSP1045.Prym.Graph.Generic
open Function
open scoped nonZeroDivisors

variable {A B : Type} [CommRing A] [CommRing B] [IsDomain A] (i : A →+* B)

lemma regular {R : Type} [CommRing R] [IsRegularRing R] (M : Submonoid R) :
    IsRegularRing (Localization M) := by
  apply isRegularRing_iff.mpr
  intro p hp
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.localizationLocalizationAtPrimeIsoLocalization M p).toRingEquiv

abbrev denom := A⁰.map i.toMonoidHom
abbrev Rx := Localization (denom i)
abbrev incl := algebraMap B (Rx i)

instance [IsRegularRing B] : IsRegularRing (Rx i) := regular _

lemma units (x : A⁰) : IsUnit ((incl i).comp i x) :=
  IsLocalization.map_units (Rx i) (⟨i x,⟨x.val,x.prop,rfl⟩⟩ : denom i)

def coeff : FractionRing A →+* Rx i :=
  IsLocalization.lift (units i)

@[simp] lemma coeff_incl (x : A) :
    coeff i (algebraMap A (FractionRing A) x) = incl i (i x) :=
  IsLocalization.lift_eq (units i) x

variable {C : Type} [Field C] (e : B →+* C) (inj : Injective (e.comp i))

include inj in
lemma nonzero (x : denom i) : IsUnit (e x) := by
  obtain ⟨x,a,ha,rfl⟩ := x
  exact isUnit_iff_ne_zero.mpr (fun h => nonZeroDivisors.ne_zero ha
    (inj (h.trans (map_zero (e.comp i)).symm)))

def evaluate : Rx i →+* C := IsLocalization.lift (nonzero i e inj)

@[simp] lemma evaluate_incl (x : B) : evaluate i e inj (incl i x) = e x :=
  IsLocalization.lift_eq (nonzero i e inj) x

theorem evaluate_coeff {e' : B →+* C} {inj' : Injective (e'.comp i)}
    (h : e.comp i = e'.comp i) :
    (evaluate i e inj).comp (coeff i) = (evaluate i e' inj').comp (coeff i) := by
  apply IsLocalization.ringHom_ext A⁰
  ext x
  simpa only [RingHom.comp_apply,coeff_incl,evaluate_incl] using DFunLike.congr_fun h x

end JSP1045.Prym.Graph.Generic
#print axioms JSP1045.Prym.Graph.Generic.regular
#print axioms JSP1045.Prym.Graph.Generic.evaluate_coeff
