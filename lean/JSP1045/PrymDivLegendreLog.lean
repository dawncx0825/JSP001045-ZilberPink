/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Coefficients/LegendreLogSolution.lean
Changes for JSP1045. Retain the exact residue matrix at zero, with
a regular factor normalized to be the identity.
-/
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreLogSolution
import OAI.NumberTheory.Transcendence.Shared.Grid.Matrix
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Vertical

noncomputable section
set_option maxHeartbeats 170000
namespace JSP1045.Prym.Cusp
open Matrix Filter Topology
open OAI.NumberTheory.Transcendence OAI.AlgebraicGeometry.ZilberPink
open PeriodBounds MarkedSystems Coefficients FlagGeneration.LogLattice LegendreFamily
open scoped Matrix.Norms.Operator

def residue (w : ℂ) : Sq := (w^2 - 1)⁻¹ • num w
def N := tau • residue 0

lemma residue_zero : residue 0 = - num 0 := by simp [residue]

lemma square : N * N = 0 := by
  rw [N,residue_zero,Matrix.smul_mul,Matrix.mul_smul,neg_mul_neg,
    num_sq (by simp [den]),smul_zero,smul_zero]

lemma nonzero : N ≠ 0 :=
  smul_ne_zero tau_ne (by rw [residue_zero];exact neg_ne_zero.mpr (num_ne 0))

lemma regular : ∀ᶠ w in 𝓝 0, DifferentiableAt ℂ residue w := by
  have a : AnalyticAt ℂ (fun w : ℂ => w^2 - 1) 0 :=
    (analyticAt_id.pow _).sub analyticAt_const
  have h : AnalyticAt ℂ (fun w : ℂ => (w^2 - 1)⁻¹) 0 := a.inv (by simp)
  filter_upwards [h.eventually_analyticAt] with w hw
  exact hw.differentiableAt.smul (num_diff w)

lemma solution {P : ℂ → GL Ix ℂ} {t : ℂ → ℂ} (h : Equation t P) (e : t =ᶠ[high] q) :
    ∃ (C : GL Ix ℂ) (G : ℂ → Sq), G 0 = 1 ∧ AnalyticAt ℂ G 0 ∧
      ∀ᶠ z in high, (P z).val = C.val * (1 + z • N) * G (q z) := by
  let ℓ (z : ℂ) := tau*z
  have dl z : HasDerivAt ℓ tau z := by simpa using (hasDerivAt_id' z).const_mul tau
  have ql z : q z = Complex.exp (ℓ z) := q_eq_exp z
  have nil : IsNilpotent (residue 0) := by
    rw [residue_zero]
    exact IsNilpotent.neg ⟨2,by rw [sq,num_sq (by simp [den])]⟩
  obtain ⟨C,G,c,G0,g,m⟩ := exists_log_form (L := high) (P := fun z => (P z).val)
    (ℓ := ℓ) (d := fun _ => tau) regular (.of_nilpotent nil)
    (fun s hs => by
      obtain ⟨U,l,o,ct,r⟩ := high_open (p := fun z => z ∈ s) hs
      exact ⟨U,l,o,isConnected_iff_connectedSpace.mpr inferInstance,r⟩)
    (funext ql ▸ qzero) (by
      filter_upwards [h,high_nhds e] with z hz ez
      refine ⟨dl _,(P z).isUnit,?_⟩
      have d := hz.2 _ ((dq z).congr_of_eventuallyEq ez)
      rw [← ql,residue,smul_smul]
      rw [ez.self_of_nhds,ode,smul_smul,
        show tau * q z * (q z * (q z ^ 2 - 1))⁻¹ = tau * (q z ^ 2 - 1)⁻¹ by
          rw [mul_inv,← mul_assoc,mul_assoc tau, mul_inv_cancel₀ (q_ne z),mul_one]] at d
      exact d)
  refine ⟨c.unit,G,G0,Complex.analyticAt_iff_eventually_differentiableAt.mpr
    (g.mono fun _ e => e.1),?_⟩
  filter_upwards [m] with z mz
  have sq0 : (ℓ z • residue 0)^2 = 0 := by
    rw [smul_pow,residue_zero,sq (-(num 0)),neg_mul_neg,num_sq (by simp [den]),smul_zero]
  have exp : NormedSpace.exp (ℓ z • residue 0) = 1 + z • N := by
    rw [Grid.exp_of_pow_zero ℂ sq0,N,smul_smul,mul_comm z]
    simp [Finset.sum_range_succ,ℓ]
  rw [mz,← ql,exp]
  rfl

end JSP1045.Prym.Cusp
#print axioms JSP1045.Prym.Cusp.solution
