/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Coefficients/TateTwist.lean
Changes for JSP1045. Normalize a comparison by an arbitrary nonzero
constant, leaving the arithmetic system, grade and weight unchanged.
-/
import JSP1045.PrymDivLegendreCusp
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.TateTwist
import OAI.NumberTheory.Transcendence.IteratedPeriods.BlockUnitaryFrames

noncomputable section
set_option maxHeartbeats 175000
namespace JSP1045.Prym.Cusp
open Matrix Filter Topology
open OAI.NumberTheory.Transcendence OAI.AlgebraicGeometry.ZilberPink
open PeriodBounds MarkedSystems Coefficients FlagGeneration.LogLattice LegendreFamily
open MumfordTate.Spec PurePeriod
open scoped Matrix.Norms.Operator

variable {H : Hall} {n : Type} [DecidableEq n] [Fintype n] (V : Coeff H n) (c : ℂˣ)

def rescale : Coeff H n :=
  { V with P := fun x => c • V.P x, c := c^2 * V.c }

lemma rescale_val (x : H.Mark) : ((rescale V c).P x).val = c.val • (V.P x).val := rfl

lemma rescale_flag (x : H.Mark) : (rescale V c).flag x = V.flag x := by
  have u : IsUnit (c.val • (1 : Matrix n n ℂ)) := (c • (1 : GL n ℂ)).isUnit
  rw [Coeff.flag,rescale_val,show c.val • (V.P x).val =
    (V.P x).val * (c.val • 1) by rw [Matrix.mul_smul,mul_one],push_mul,
    IteratedPeriods.push_standardFiltration_of_shiftGE u (ShiftGE.one.smul _)]
  rfl

variable {V}

lemma rescale_good (h : V.Good) : (rescale V c).Good where
  P_eq s t e := by
    apply Units.ext
    rw [Units.val_mul,rescale_val,rescale_val,h.P_eq s t e,Units.val_mul,Matrix.mul_smul]
    rfl
  anti s := by rw [rescale_flag];exact h.anti s
  sign := h.sign
  pol s := by
    rw [rescale_val,transpose_smul]
    change _ * V.B.Q * _ = (c.val ^ 2 * V.c.val) • _
    rw [Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,h.pol,sq,mul_smul,mul_smul]
    rfl
  integral := h.integral
  bettiIntegral := h.bettiIntegral
  fits g i j := by
    rw [rescale_val,Matrix.smul_mul]
    exact (h.fits g i j).const_mul _
  griff := h.griff
  moderate := by
    intro X _ _ _ x hc hs g hg
    obtain ⟨p,q⟩ := h.moderate x hc hs g hg
    exact ⟨fun i j => (Growth.const c.val).mul (p i j),
      fun i j => (Growth.const (c⁻¹).val).mul (q i j)⟩

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {W : Coeff (line E).H Ix}

lemma rescale_spec (h : LegendreFamily.Spec W) : LegendreFamily.Spec (rescale W c) where
  good := rescale_good c h.good
  weight := h.weight
  grade := h.grade
  crossed := h.crossed
  growth a x y b ca hx hy nz e := by
    obtain ⟨p,u⟩ := h.growth a x y b ca hx hy nz e
    have eq (z) : (rescale W c).P (a z) * gauge (b z) = c • (W.P (a z) * gauge (b z)) := by
      apply Units.ext
      rw [Units.val_mul,rescale_val,Matrix.smul_mul]
      rfl
    simp_rw [eq]
    exact ⟨(Soft.const c.val).smul p,(Soft.const (c⁻¹).val).smul u⟩

lemma rescale_calibrated (h : Calibrated W) : Calibrated (rescale W c) := by
  intro a ca
  filter_upwards [h a ca] with z hz
  refine ⟨hz.1,fun v hv => ?_⟩
  simp only [Function.comp_apply,rescale_val,Matrix.smul_mul]
  exact (hz.2 v hv).const_smul c.val

end JSP1045.Prym.Cusp
#print axioms JSP1045.Prym.Cusp.rescale_spec
#print axioms JSP1045.Prym.Cusp.rescale_calibrated
