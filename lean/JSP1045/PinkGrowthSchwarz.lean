import OAI.NumberTheory.Transcendence.Shared.TaylorSeries

/-! A directional Taylor estimate on two concentric balls. -/
noncomputable section
namespace JSP1045.PinkGrowth
open Set Filter Topology Metric PowerSeries OAI.NumberTheory.Transcendence

lemma schwarz {f : ℂ → ℂ} (h : DiffContOnCl ℂ f (ball 0 2))
    {R : ℝ} (b : ∀ z ∈ sphere (0 : ℂ) 2, ‖f z‖ ≤ R)
    {N : ℕ} (e : ∀ n < N, coeff n (taylorSeries 0 f) = 0) :
    ‖f 1‖ ≤ 2 * R / 2 ^ N := by
  have s := hasSum_taylorSeries h.differentiableOn (z := 1) (by simp)
  simp only [sub_zero,one_pow,mul_one] at s
  have t := (hasSum_nat_add_iff' N).mpr s
  rw [Finset.sum_eq_zero (fun i hi => e i (Finset.mem_range.mp hi)), sub_zero] at t
  have bound : HasSum (fun i => R / 2 ^ N * ((1 : ℝ) / 2) ^ i) (2 * R / 2 ^ N) := by
    convert (hasSum_geometric_of_lt_one (r := (1 : ℝ)/2) (by norm_num) (by norm_num)).mul_left
      (R / 2 ^ N) using 1
    ring
  refine t.norm_le_of_bounded bound fun i =>
    (norm_coeff_taylorSeries_le (by norm_num) h b _).trans ?_
  rw [pow_add, mul_comm ((2 : ℝ) ^ i), ← div_div, one_div, inv_pow, div_eq_mul_inv _ ((2 : ℝ) ^ i)]

variable {I J : Type} [Fintype I] [Fintype J]

lemma radial {f : (I → ℂ) → ℂ} {p : FormalMultilinearSeries ℂ (I → ℂ) ℂ}
    (hp : HasFPowerSeriesAt f p 0) (v : I → ℂ) (n : ℕ) :
    coeff n (taylorSeries 0 (fun z : ℂ => f (z • v))) = p n (fun _ => v) := by
  let u : ℂ →L[ℂ] (I → ℂ) := (ContinuousLinearMap.id ℂ ℂ).smulRight v
  have h : HasFPowerSeriesAt f p (u 0) := by rwa [map_zero]
  change coeff n (taylorSeries 0 (f ∘ u)) = _
  rw [coeff_taylorSeries_of_hasFPowerSeriesAt h.compContinuousLinearMap]
  change p n (fun _ => (1 : ℂ) • v) = _
  simp only [one_smul]

lemma schwarz_sum {f : J → (I → ℂ) → ℂ}
    {p : J → FormalMultilinearSeries ℂ (I → ℂ) ℂ}
    (hp : ∀ j, HasFPowerSeriesAt (f j) (p j) 0)
    (v : I → ℂ) (c : J → ℂ)
    (h : DiffContOnCl ℂ (fun z : ℂ => ∑ j, c j * f j (z • v)) (ball 0 2))
    {R : ℝ} (b : ∀ z ∈ sphere (0 : ℂ) 2, ‖∑ j, c j * f j (z • v)‖ ≤ R)
    {N : ℕ} (e : ∀ n < N, ∑ j, c j * p j n (fun _ => v) = 0) :
    ‖∑ j, c j * f j v‖ ≤ 2 * R / 2 ^ N := by
  have ha (j : J) : AnalyticAt ℂ (fun z : ℂ => c j * f j (z • v)) 0 :=
    analyticAt_const.mul (AnalyticAt.comp (f := fun z : ℂ => z • v)
      (by simp only [zero_smul]; exact (hp j).analyticAt) (analyticAt_id.smul analyticAt_const))
  have e' (n : ℕ) (hn : n < N) :
      coeff n (taylorSeries 0 (fun z : ℂ => ∑ j, c j * f j (z • v))) = 0 := by
    rw [taylorSeries_fun_sum (s := Finset.univ) (fun j _ => ha j), map_sum]
    simp_rw [taylorSeries_const_mul, coeff_C_mul, fun j => radial (hp j) v n]
    exact e n hn
  simpa only [one_smul] using schwarz h b e'

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.schwarz_sum
