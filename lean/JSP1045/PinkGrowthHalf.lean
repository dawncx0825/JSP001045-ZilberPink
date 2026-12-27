import Mathlib.Analysis.Complex.PhragmenLindelof

/-! A maximum principle for polynomial growth along a cusp ray.
The right half-plane is used so that the point sampled is 1. -/
noncomputable section
namespace JSP1045.PinkGrowth
open Filter Topology Asymptotics Complex

lemma half_bound {f : ℂ → ℂ} {M : ℝ}
    (hf : ∀ z : ℂ, 0 ≤ z.re → DifferentiableAt ℂ f z)
    (hm : ∃ C : ℝ, 0 ≤ C ∧ ∃ p : ℕ, ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ C * (1 + ‖z‖) ^ p)
    (hb : ∀ t : ℝ, ‖f (t * I)‖ ≤ M) : ‖f 1‖ ≤ M := by
  obtain ⟨C,hC,p,hp⟩ := hm
  let g (ε : ℝ) (z : ℂ) := f z / (1 + (ε : ℂ) * z)^p
  have est (ε : ℝ) (hε : 0 < ε) : ‖g ε 1‖ ≤ M := by
    have lo (z : ℂ) (hz : 0 ≤ z.re) : 1 ≤ ‖1 + (ε : ℂ) * z‖ := by
      refine le_trans ?_ (re_le_norm _)
      simpa [Complex.add_re, Complex.re_ofReal_mul] using mul_nonneg hε.le hz
    have bd (z : ℂ) (hz : 0 ≤ z.re) :
        ‖g ε z‖ ≤ C * (1 + 2 / ε) ^ p := by
      have t := lo z hz
      have w : ε * ‖z‖ ≤ 2 * ‖1 + (ε : ℂ) * z‖ := by
        rw [show ε * ‖z‖ = ‖(ε : ℂ) * z‖ by rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hε.le]]
        refine (norm_le_norm_sub_add _ (-1)).trans ?_
        rw [sub_neg_eq_add,add_comm _ (1 : ℂ),norm_neg,norm_one]
        linarith
      have u : 1 + ‖z‖ ≤ (1 + 2 / ε) * ‖1 + (ε : ℂ) * z‖ := by
        rw [add_mul,one_mul,div_mul_eq_mul_div]
        exact add_le_add t ((le_div_iff₀' hε).mpr w)
      unfold g
      rw [norm_div,norm_pow,div_le_iff₀ (pow_pos (zero_lt_one.trans_le t) _),
        mul_assoc,← mul_pow]
      exact (hp z hz).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) u _) hC)
    have gd : DiffContOnCl ℂ (g ε) {z | 0 < z.re} := by
      apply DifferentiableOn.diffContOnCl
      intro z hz
      rw [closure_setOfPred_lt_re] at hz
      have hD : DifferentiableAt ℂ (fun t : ℂ => (1 + (ε : ℂ) * t)^p) z := by fun_prop
      exact ((hf z hz).div hD
        (pow_ne_zero p (norm_pos_iff.mp (zero_lt_one.trans_le (lo z hz))))).differentiableWithinAt
    refine PhragmenLindelof.right_half_plane_of_bounded_on_real gd
      ⟨0,by norm_num,0,IsBigO.of_bound (C * (1 + 2 / ε) ^ p) ?_⟩
      ⟨C * (1 + 2 / ε) ^ p,?_⟩ ?_ (by simp)
    · refine eventually_inf_principal.mpr (Eventually.of_forall fun z hz => ?_)
      simpa using bd z (le_of_lt hz)
    · change ∀ᶠ x : ℝ in atTop, ‖g ε x‖ ≤ C * (1 + 2 / ε)^p
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      exact bd _ (by simpa)
    · intro y
      unfold g
      rw [norm_div,norm_pow]
      exact (div_le_self (norm_nonneg _)
        (one_le_pow₀ (lo (y * I) (by simp)))).trans (hb y)
  have t : Tendsto (fun ε : ℝ => ‖g ε 1‖) (𝓝[>] 0) (𝓝 ‖f 1‖) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have c : ContinuousAt (fun ε : ℝ => ‖g ε 1‖) 0 := by
      unfold g
      fun_prop (disch := simp)
    simpa [g] using c.tendsto
  exact le_of_tendsto t (eventually_mem_nhdsWithin.mono est)

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.half_bound
