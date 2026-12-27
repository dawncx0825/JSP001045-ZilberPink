/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Coefficients/CuspTransvection.lean
Changes for JSP1045. Keep the coordinate change and the residue of
every based meridian, including the regular comparison matrix.
-/
import JSP1045.PrymDivLegendreLog

noncomputable section
set_option maxHeartbeats 140000
namespace JSP1045.Prym.Cusp
open Matrix Filter Topology
open OAI.NumberTheory.Transcendence OAI.AlgebraicGeometry.ZilberPink
open PeriodBounds MarkedSystems Coefficients FlagGeneration.LogLattice LegendreFamily
open scoped Matrix.Norms.Operator

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {V : Coeff (line E).H Ix}

def Calibrated (V : Coeff (line E).H Ix) : Prop :=
  ∀ a : ℂ → (line E).H.Mark, (∀ᶠ z in high, ContinuousAt a z) →
    Equation (coord ∘ a) (V.P ∘ a)

structure Comparison (T C : GL Ix ℂ) (P : ℂ → GL Ix ℂ) (G : ℂ → Sq) : Prop where
  zero : G 0 = 1
  regular : AnalyticAt ℂ G 0
  raw : ∀ᶠ z in high, (P z).val = C.val * (1 + z • N) * G (q z)
  relation : (T.val - 1) * C.val = C.val * N

theorem comparison (g : V.Good) (c : Calibrated V)
    {a : ℂ → (line E).H.Mark} {T : GL Ix ℂ}
    (m : Meridian V.toArithmeticSystem a T) (e : coord ∘ a =ᶠ[high] q) :
    ∃ C G, Comparison T C (V.P ∘ a) G := by
  obtain ⟨C,G,g0,hg,f⟩ := solution (c a m.cont) e
  refine ⟨C,G,g0,hg,f,?_⟩
  obtain ⟨z,v0,v1,l,h⟩ := (f.and ((high_step.eventually f).and m.period)).exists
  simp only [Function.comp_apply] at v0 v1
  have p : (V.P (a (z+1))).val = T.val * (V.P (a z)).val := by
    rw [g.P_eq _ _ l,h,Units.val_mul]
  have eq : T.val * C.val = C.val * (1+N) := by
    have h := (V.P (a z)).isUnit
    rw [v0] at h
    have u := isUnit_of_mul_isUnit_right h
    have x : (1 + z • N) * (1 - z • N) = (1 : Sq) := by
      rw [mul_sub,mul_one,add_mul,one_mul,Matrix.smul_mul,Matrix.mul_smul,square,
        smul_zero,smul_zero,add_zero,add_sub_cancel_right]
    apply (isUnit_of_mul_isUnit_left (x.symm ▸ isUnit_one :
      IsUnit ((1 + z • N) * (1 - z • N)))).mul_left_inj.mp
    apply u.mul_left_inj.mp
    rw [mul_assoc,mul_assoc,← mul_assoc C.val,← v0,← p,v1,show q (z+1) = q z from q_step z,
      mul_assoc C.val (1 + N)]
    rw [add_smul,one_smul,add_mul,one_mul,mul_add N,mul_one,Matrix.mul_smul,square,
      smul_zero,add_zero,add_assoc]
  rw [sub_mul,eq,one_mul,mul_add,mul_one,add_sub_cancel_left]

namespace Comparison
variable {T C : GL Ix ℂ} {P : ℂ → GL Ix ℂ} {G : ℂ → Sq} (c : Comparison T C P G)
include c

theorem nontrivial : T.val ≠ 1 := by
  intro e
  apply nonzero
  apply C.mul_right_inj.mp
  rw [← c.relation,e,sub_self,zero_mul,mul_zero]

theorem nil : (T.val-1)^2 = 0 := by
  apply C.mul_left_inj.mp
  rw [sq,mul_assoc,c.relation,← mul_assoc,c.relation,mul_assoc,square,mul_zero,zero_mul]

theorem limit : Tendsto (fun z => (1 - z • (T.val - 1)) * (P z).val) high (𝓝 C.val) := by
  have h : Tendsto G (𝓝 0) (𝓝 (1 : Sq)) := c.zero ▸ c.regular.continuousAt.tendsto
  refine (show Tendsto (fun z => C.val * G (q z)) high (𝓝 C.val) from by
    simpa only [mul_one, Function.comp_apply] using (tendsto_const_nhds (x := C.val)).mul (h.comp qzero)).congr' ?_
  filter_upwards [c.raw] with z hz
  have t : (1 - z • (T.val - 1)) * C.val = C.val * (1 - z • N) := by
    rw [sub_mul,one_mul,Matrix.smul_mul,c.relation,mul_sub,mul_one,Matrix.mul_smul]
  rw [hz,← mul_assoc,← mul_assoc,t,mul_assoc C.val]
  have e : (1 - z • N) * (1 + z • N) = (1 : Sq) := by
    rw [sub_mul,one_mul,mul_add,mul_one,Matrix.smul_mul,Matrix.mul_smul,square,
      smul_zero,smul_zero,add_zero,add_sub_cancel_right]
  rw [e,mul_one]

end Comparison
end JSP1045.Prym.Cusp
#print axioms JSP1045.Prym.Cusp.comparison
#print axioms JSP1045.Prym.Cusp.Comparison.limit
