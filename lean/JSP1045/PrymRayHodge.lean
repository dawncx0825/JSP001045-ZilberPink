/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/HodgeMetric/LimitFlag.lean
Changes for JSP1045. Work with the actual coefficient disk and a
filtered change of basis, without a global NearbyMark or boundary pair.
-/
module
import all JSP1045.ArithMovingCusp
public import JSP1045.PrymHodgeRebase
public import OAI.NumberTheory.Transcendence.Schanuel.Interpolation.Dilation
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

theorem ray_hodge {α : Type} {l : Filter α} [l.NeBot] {z : α → ℂ}
    (g : V.Good) (m : Meridian V.toArithmeticSystem a T)
    (glass : ∀ᶠ t in Coefficients.high, Glass a t)
    (nil : IsNilpotent N) (U C : GL n ℂ) (rat : Groups.IsRationalPoint ℚ U.val)
    (ex : U.val * T.val = NormedSpace.exp N * U.val)
    (tz : Tendsto z l Coefficients.high)
    (lim : Tendsto (fun i => NormedSpace.exp ((-z i) • N) * U.val * (V.P (a (z i))).val)
      l (𝓝 C.val)) :
    let F := push C.val (standardFiltration V.grade)
    Lowers N F ∧ ∃ M : Groups.MHS n, M.F = F ∧ M.W = fun j => mw N (j - V.w) := by
  obtain ⟨r,h⟩ := g.vertical m glass
  obtain ⟨K,c⟩ := exists_uniformPeriodBound V.B V.w h.quasiUnipotent
  have p : NormedSpace.exp N = (NormedSpace.exp N)^1 := (pow_one _).symm
  have e : N = logarithm (NormedSpace.exp N) := by
    simpa using eq_smul_logarithm zero_lt_one nil p
  have sq := logarithm_intertwine h.quasiUnipotent
    (IsUnipotentCover.of_log zero_lt_one nil p).quasi ex
  rw [← e] at sq
  have tr (t : ℂ) : NormedSpace.exp (t • N) * U.val =
      U.val * NormedSpace.exp (t • logarithm T.val) := by
    apply Schanuel.Interpolation.through_exp
    rw [Matrix.smul_mul,Matrix.mul_smul,sq]
  let D := U⁻¹ * C
  have lim' : Tendsto (fun i => NormedSpace.exp ((-z i) • logarithm T.val) *
      (V.P (a (z i))).val) l (𝓝 D.val) := by
    apply (lim.const_mul U⁻¹.val).congr
    intro i
    rw [tr,← Matrix.mul_assoc,← Matrix.mul_assoc,Units.inv_mul,one_mul]
  have f : ConvergesByGauges l (fun i => monodromyShift (logarithm T.val) (-z i)
      (V.flag (a (z i)))) (push D.val (standardFiltration V.grade)) := by
    refine ⟨fun i => NormedSpace.exp ((-z i) • logarithm T.val) *
      (V.P (a (z i))).val * D⁻¹.val,?_,?_⟩
    · simpa only [Units.mul_inv] using lim'.mul_const D⁻¹.val
    exact .of_forall fun i => by
      dsimp only [monodromyShift,Coeff.flag]
      rw [← push_mul,← push_mul,Matrix.mul_assoc _ D⁻¹.val,Units.inv_mul,Matrix.mul_one]
  have eq := f.unique (h.hasUntwistedLimit.comp tz)
  have mhs : ∃ M : Groups.MHS n, M.F = limitFlag T.val (V.flag ∘ a) ∧
      M.W = fun j => mw (logarithm T.val) (j - V.w) := by
    simpa [monodromyShift_zero] using (shiftedNilpotentOrbit c h 0).mhs RayControl.assemblyStep
  have b := rebase U rat sq (lowers_limitFlag h) mhs
  rw [← eq,← push_mul,show U.val * D.val = C.val from congrArg Units.val
    (mul_inv_cancel_left U C)] at b
  exact b

end JSP1045.Prym.Disk
#print axioms JSP1045.Prym.Disk.ray_hodge
