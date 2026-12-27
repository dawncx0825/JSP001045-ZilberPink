/-
SPDX-License-Identifier: Apache-2.0
The polynomial and localization arguments adapt OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Tangent/RootDiagram.lean
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Tangent/Diagram.lean
Changes for JSP1045. Treat units independent of the original parameter.
-/
import JSP1045.PrymUnitAxis

noncomputable section
namespace JSP1045.Prym.UnitAxis
open Polynomial OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent
variable {A : Type} [CommRing A] {X : Type} [TopologicalSpace X]

theorem cont {f : X → R A →+* ℂ}
    (h : ∀ a, Continuous (fun x => f x (base A a)))
    (k : Continuous (fun x => f x (v A))) : Continuous f := by
  have p (y : Polynomial A) : Continuous (fun x => f x (poly A y)) := by
    induction y using Polynomial.induction_on' with
    | add _ _ u w => simp only [map_add];exact u.add w
    | monomial n a =>
      simp only [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow]
      exact (h a).mul (k.pow n)
  apply continuous_points.mpr
  intro y
  obtain ⟨n,a,e⟩ := IsLocalization.Away.surj (Polynomial.X : Polynomial A) y
  have hn (x : X) : f x (v A) ^ n ≠ 0 := (((unit A).map _).pow _).ne_zero
  refine ((p a).div (k.pow n) hn).congr fun x => ?_
  apply (div_eq_iff (hn x)).mpr
  simpa using! congrArg (f x) e.symm

end JSP1045.Prym.UnitAxis
#print axioms JSP1045.Prym.UnitAxis.cont
