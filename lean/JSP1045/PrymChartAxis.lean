/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/FlagGeneration/CurveDetection/SmoothCoordinate.lean
Changes for JSP1045. Use the actual differential basis of a curve
induction chart in place of polynomial partial derivatives.
-/
import JSP1045.PrymBankPath
import OAI.AlgebraicGeometry.ZilberPink.Tangent.Coordinate
import OAI.NumberTheory.Transcendence.Geo.Smooth.RingCriterion

noncomputable section
namespace JSP1045.Prym.Bank
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent
open Polynomial KaehlerDifferential Lattice.Chart
variable {S : Hall}

theorem clear_time (b : CurveInduction S) : Clear b.t := by
  have : Algebra.FormallyEtale ℚ S.E := .of_isSeparable ..
  have : Algebra.FinitePresentation ℚ S.E :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.Etale ℚ S.E := .mk
  have : Algebra.Smooth ℚ b.Y.A := .comp ℚ S.E b.Y.A
  let v (_ : Unit) := b.t
  have c : (algebraMap ℚ b.Y.A).FormalCoord v := by
    rw [RingHom.formalCoord_iff]
    refine ⟨inferInstance,Finsupp.lsingle () ∘ₗ (base b).dx.coord none,fun | () => ?_⟩
    have k : D ℚ b.Y.A b.t = (base b).dx none := ((base b).basis none).symm
    simp [v,k]
  let f := MvPolynomial.eval₂Hom (algebraMap ℚ b.Y.A) v
  let g := (MvPolynomial.uniqueAlgEquiv ℚ Unit).symm
  have e : axis b.t = f.comp g.toAlgHom.toRingHom := by
    apply axis_ext
    have gx : g X = MvPolynomial.X () := by apply g.eq_symm_apply.mp; simp [g]
    rw [axis_X]
    change _ = f (g X)
    rw [gx]
    exact (MvPolynomial.eval₂Hom_X' _ v ()).symm
  unfold Clear
  rw [e]
  apply (RingHom.Smooth.of_bijective (f := g.toAlgHom.toRingHom) g.bijective).comp
  exact c.smooth_eval₂ (RingHom.finitePresentation_algebraMap.mpr inferInstance)

end JSP1045.Prym.Bank
#print axioms JSP1045.Prym.Bank.clear_time
