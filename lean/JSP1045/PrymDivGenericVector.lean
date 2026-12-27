import JSP1045.PrymDivCoeffRing
import Mathlib.RingTheory.Localization.Integer
/-! A common scalar denominator over the geometric base, valid for
all specializations injective on the original coefficients. -/
noncomputable section
namespace JSP1045.Prym.Graph.Generic
open Function
variable {A B n : Type} [CommRing A] [CommRing B] [IsDomain A] [Fintype n]
    (i : A →+* B)

theorem vector (i₀ : Injective i) (z : n → Rx i) :
    ∃ (d : B) (u : n → B), d ≠ 0 ∧ ∀ {C : Type} [Field C] (e : B →+* C)
      (j : Injective (e.comp i)), e d ≠ 0 ∧
      evaluate i e j ∘ z = (e d)⁻¹ • (e ∘ u) := by
  obtain ⟨d,h⟩ := IsLocalization.exist_integer_multiples_of_finite (denom i) z
  choose u nu using h
  refine ⟨d.val,u,?_,?_⟩
  · obtain ⟨b,x,hx,rfl⟩ := d
    exact fun h => nonZeroDivisors.ne_zero hx (i₀ (h.trans (map_zero i).symm))
  intro C hc e j
  have nz := (nonzero i e j d).ne_zero
  refine ⟨nz,?_⟩
  funext k
  change evaluate i e j (z k) = (e d.val)⁻¹ * e (u k)
  have g : incl i (u k) = incl i d.val * z k := (nu k).trans (Algebra.smul_def _ _)
  have m := congrArg (evaluate i e j) g
  rw [map_mul,evaluate_incl,evaluate_incl] at m
  rw [m,← mul_assoc,inv_mul_cancel₀ nz,one_mul]

end JSP1045.Prym.Graph.Generic
#print axioms JSP1045.Prym.Graph.Generic.vector
