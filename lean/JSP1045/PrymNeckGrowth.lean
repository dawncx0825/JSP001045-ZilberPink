import JSP1045.PrymNeckHalf

/-! Scalar and vector estimates for removing meromorphic poles by
nilpotent untwisting along a positive real ray of time ε². -/
noncomputable section
set_option maxHeartbeats 280000
namespace JSP1045.Prym.Neck
open Filter Topology
local notation "𝓕" => 𝓝[>] (0 : ℝ)

def Slow (f : ℝ → ℂ) : Prop :=
  ∀ k : ℕ, Tendsto (fun ε : ℝ => ((ε:ℂ)^2 * (Real.log (ε^2) : ℂ)^k) * f ε) 𝓕 (𝓝 0)

theorem decay (k : ℕ) :
    Tendsto (fun ε : ℝ => (ε:ℂ)^2 * (Real.log (ε^2) : ℂ)^k) 𝓕 (𝓝 0) := by
  have s : Tendsto (fun ε : ℝ => ε^2) 𝓕 𝓕 := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (show Tendsto (fun x : ℝ => x) 𝓕 (𝓝 0) from
      tendsto_id.mono_right nhdsWithin_le_nhds).pow 2,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact sq_pos_of_pos (show 0 < x from hx)
  have d := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).comp
    (tendsto_inv_nhdsGT_zero.comp s)
  have t := Complex.continuous_ofReal.continuousAt.tendsto.comp (d.const_mul ((-1:ℝ)^k))
  rw [mul_zero,Complex.ofReal_zero] at t
  apply t.congr'
  filter_upwards with ε
  simp only [Function.comp_apply,one_mul,add_zero,div_inv_eq_mul,Real.log_inv,
    ← mul_assoc,← mul_pow,neg_one_mul,neg_neg,Complex.ofReal_mul,Complex.ofReal_pow]
  ring

namespace Slow
variable {f g : ℝ → ℂ}

theorem of_limit {v : ℂ} (h : Tendsto f 𝓕 (𝓝 v)) : Slow f := by
  intro k
  simpa only [zero_mul] using (decay k).mul h

theorem add (h : Slow f) (p : Slow g) : Slow (fun x => f x + g x) := by
  intro k
  simpa only [mul_add,add_zero] using (h k).add (p k)

theorem sub (h : Slow f) (p : Slow g) : Slow (fun x => f x - g x) := by
  intro k
  simpa only [mul_sub,sub_zero] using (h k).sub (p k)

theorem mul_const (h : Slow f) (v : ℂ) : Slow (fun x => f x * v) := by
  intro k
  simpa only [mul_assoc,zero_mul] using (h k).mul_const v

theorem congr (h : Slow f) (e : f =ᶠ[𝓕] g) : Slow g := by
  intro k
  apply (h k).congr'
  filter_upwards [e] with x hx
  rw [hx]

theorem log : Slow (fun ε => (Real.log (ε^2) : ℂ)) := by
  intro k
  simpa only [pow_succ,mul_assoc] using decay (k+1)

theorem scaled (h : Slow f) (c : ℂ) (k : ℕ) :
    Tendsto (fun ε : ℝ => ((ε:ℂ)^2 * (c * (Real.log (ε^2) : ℂ))^k) * f ε) 𝓕 (𝓝 0) := by
  have t := (h k).const_mul (c^k)
  rw [mul_zero] at t
  exact t.congr' (Eventually.of_forall fun ε => by simp only [mul_pow];ring)

theorem vector {n : Type} {F : ℝ → n → ℂ} (h : ∀ i, Slow (fun ε => F ε i)) (c : ℂ) (k : ℕ) :
    Tendsto (fun ε : ℝ => ((ε:ℂ)^2 * (c * (Real.log (ε^2) : ℂ))^k) • F ε) 𝓕 (𝓝 0) :=
  tendsto_pi_nhds.mpr fun i => (h i).scaled c k

end Slow
end JSP1045.Prym.Neck
#print axioms JSP1045.Prym.Neck.Slow.vector
