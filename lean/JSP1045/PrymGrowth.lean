/-
SPDX-License-Identifier: Apache-2.0
The finite sum bound adapts OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Jacobi/Coefficients/LogLimit.lean
Changes for JSP1045. Use a nilpotent operator on any local frame,
without a Pink datum, and a regular factor on a germ.
-/
module
public import JSP1045.PrymLimit

@[expose] public section
noncomputable section
namespace JSP1045.Prym
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
open Matrix Filter _root_.Topology Asymptotics
open scoped Matrix.Norms.Elementwise

variable {n α : Type} [Fintype n] [DecidableEq n] {l : Filter α}

def waveUnit (N : Matrix n n ℂ) (z : ℂ) : GL n ℂ :=
  ⟨wave N z,wave N (-z),by rw [← wave_add,add_neg_cancel,wave_zero],
    by rw [← wave_add,neg_add_cancel,wave_zero]⟩

lemma waveUnit_neg (N : Matrix n n ℂ) (z : ℂ) : waveUnit N (-z) = (waveUnit N z)⁻¹ :=
  Units.ext rfl

theorem nil_growth {N : Matrix n n ℂ} (h : IsNilpotent N) (z : α → ℂ)
    {A B : α → GL n ℂ} {a b} (ha : Tendsto A l (𝓝 a)) (hb : Tendsto B l (𝓝 b)) :
    (fun i => (A i * waveUnit N (z i) * B i).val) =O[l]
      (fun i => (1 + ‖z i‖) ^ Fintype.card n) := by
  have expand (w : ℂ) : (waveUnit N w).val =
      ∑ i ∈ Finset.range (Fintype.card n), (w^i / (i.factorial:ℂ)) • N^i := by
    change wave N w = _
    rw [wave,Grid.exp_of_pow_zero ℂ (Groups.isNilpotent_iff_pow_card.mp (h.smul w))]
    simp_rw [smul_pow,smul_smul,div_eq_inv_mul]
  simp_rw [Units.val_mul,expand,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,
    Matrix.smul_mul,div_eq_mul_inv,mul_smul]
  refine IsBigO.fun_sum (fun j m => ?_)
  have pow : (fun i => z i ^ j) =O[l] (fun i => (1 + ‖z i‖) ^ Fintype.card n) := by
    refine isBigO_of_le _ fun i => ?_
    rw [norm_pow,Real.norm_of_nonneg (by positivity)]
    exact (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) j).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (Finset.mem_range.mp m).le)
  have v := ((Units.continuous_val.tendsto _ |>.comp ha).mul_const (N ^ j)).mul
    (Units.continuous_val.tendsto _ |>.comp hb)
  simpa only [smul_eq_mul,mul_one] using! pow.smul
    ((v.const_smul (j.factorial : ℂ)⁻¹).isBigO_one ℝ)

/-- Convergence after a local change of marking and removal of the
nilpotent logarithm. Interior limits can use N = 0. -/
def Regular (P : α → GL n ℂ) (z : α → ℂ) (l : Filter α) : Prop :=
  ∃ (N : Matrix n n ℂ) (_ : IsNilpotent N) (a b : GL n ℂ),
    Tendsto (fun i => waveUnit N (-z i) * a * P i) l (𝓝 b)

theorem Regular.mild {z : α → ℂ} {P : α → GL n ℂ} (reg : Regular P z l) :
    ∃ k : ℕ,
      (fun i => (P i).val) =O[l] (fun i => (1 + ‖z i‖)^k) ∧
      (fun i => (P i)⁻¹.val) =O[l] (fun i => (1 + ‖z i‖)^k) := by
  obtain ⟨N,h,a,b,t⟩ := reg
  refine ⟨Fintype.card n, ?_, ?_⟩
  · simpa [waveUnit_neg,_root_.mul_assoc] using
      nil_growth h z (tendsto_const_nhds (x := a⁻¹)) t
  · simpa [_root_.mul_assoc] using
      nil_growth h (fun i => -z i) t.inv (tendsto_const_nhds (x := a))

end JSP1045.Prym
#print axioms JSP1045.Prym.Regular.mild
