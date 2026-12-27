/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/HodgeMetric/LimitFlag.lean
Changes for JSP1045. Work with the actual coefficient disk and a
filtered change of basis, without a global NearbyMark or boundary pair.
-/
module
import all JSP1045.ArithMovingCusp
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.QuasiUnipotence
public import OAI.NumberTheory.Transcendence.IteratedPeriods.PeriodMapLimits
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VDisc
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.RWeight

@[expose] public section
noncomputable section
set_option maxHeartbeats 295000
namespace JSP1045.Prym.Disk
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Coefficients
open Filter _root_.Topology MumfordTate.Spec IteratedPeriods IteratedPeriods.Monodromy
open scoped Matrix.Norms.Elementwise
variable {n : Type} [DecidableEq n] [Fintype n] {H : Hall} {V : Coeff H n}
    {T : GL n ℂ} {N : Matrix n n ℂ} {a : ℂ → H.Mark}

theorem hodge (g : V.Good) (m : Meridian V.toArithmeticSystem a T)
    (glass : ∀ᶠ z in Coefficients.high, Glass a z)
    (nil : IsNilpotent N) (ex : NormedSpace.exp N = T.val)
    (P : ℂ → GL n ℂ) (C : GL n ℂ)
    (eq : ∀ᶠ z in Coefficients.high, V.flag (a z) =
      push (P z).val (standardFiltration V.grade))
    (lim : Tendsto (fun z => NormedSpace.exp ((-z) • N) * (P z).val)
      Coefficients.high (𝓝 C.val)) :
    let F := push C.val (standardFiltration V.grade)
    Lowers N F ∧ ∃ M : Groups.MHS n, M.F = F ∧ M.W = fun j => mw N (j - V.w) := by
  obtain ⟨r,h⟩ := g.vertical m glass
  obtain ⟨K,c⟩ := exists_uniformPeriodBound V.B V.w h.quasiUnipotent
  have e : N = logarithm T.val := by
    simpa using eq_smul_logarithm zero_lt_one nil (T := T.val) (by rw [pow_one]; exact ex)
  let F := push C.val (standardFiltration V.grade)
  have f : HasUntwistedLimit N (V.flag ∘ a) F := by
    refine ⟨fun z => NormedSpace.exp ((-z) • N) * (P z).val * C⁻¹.val,?_,?_⟩
    · simpa only [Units.mul_inv] using lim.mul_const C⁻¹.val
    filter_upwards [eq] with z hz
    rw [Function.comp_apply,hz]
    unfold F monodromyShift
    rw [← push_mul,← push_mul,Matrix.mul_assoc _ C⁻¹.val,Units.inv_mul,Matrix.mul_one]
  change Lowers N F ∧ ∃ M : Groups.MHS n, M.F = F ∧ M.W = fun j => mw N (j - V.w)
  rw [e] at f ⊢
  rw [ConvergesByGauges.unique f h.hasUntwistedLimit]
  refine ⟨lowers_limitFlag h,?_⟩
  simpa [monodromyShift_zero] using (shiftedNilpotentOrbit c h 0).mhs RayControl.assemblyStep

end JSP1045.Prym.Disk
#print axioms JSP1045.Prym.Disk.hodge
