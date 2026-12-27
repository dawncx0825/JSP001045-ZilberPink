import JSP1045.PrymMarkCurveTest
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Interpolation at the cusp. The real part of the logarithm may
escape arbitrarily fast compared with its imaginary part. -/
noncomputable section
set_option maxHeartbeats 260000
namespace JSP1045.Prym.Fan
open Filter Topology Set Metric
open scoped unitInterval OnePoint

variable {t : ℕ → I} (h : StrictAnti t) (pos : ∀ n, 0 < t n) (lim : Tendsto t atTop (𝓝 0))

include h pos lim in
lemma interpolate_pos {x : ℕ → ℝ} (s : Tendsto x atTop (𝓝 0)) (xp : ∀ n, 0 < x n) :
    ∃ f : C(I,ℝ), f 0 = 0 ∧ (∀ n, f (t n) = x n) ∧ ∀ i, 0 < i → 0 < f i := by
  obtain ⟨g,g0,e⟩ := interpolate_real h pos lim s
  let d : OnePoint ℕ → I := OnePoint.rec 0 t
  have c : Continuous d := (OnePoint.continuous_iff_from_nat _).mpr lim
  let S := range d
  have cl : IsClosed S := (isCompact_range c).isClosed
  have m : (0:I) ∈ S := ⟨∞,rfl⟩
  refine ⟨⟨fun i => |g i| + infDist i S,g.continuous.abs.add (continuous_infDist_pt S)⟩,?_,?_,?_⟩
  · simp [g0,infDist_zero_of_mem m]
  · intro n
    have u : t n ∈ S := ⟨(n:OnePoint ℕ),rfl⟩
    simp [e,abs_of_pos (xp n),infDist_zero_of_mem u]
  intro i hi
  change 0 < |g i| + infDist i S
  by_cases a : i ∈ S
  · rw [infDist_zero_of_mem a,add_zero]
    obtain ⟨k,rfl⟩ := a
    induction k using OnePoint.rec with
    | infty => exact (lt_irrefl (0:I) hi).elim
    | coe n => change 0 < |g (t n)|;rw [e,abs_of_pos (xp n)];exact xp n
  exact add_pos_of_nonneg_of_pos (abs_nonneg _) ((cl.notMem_iff_infDist_pos ⟨_,m⟩).mp a)

include h pos lim in
lemma interpolate_free (x : ℕ → ℝ) :
    ∃ f : I → ℝ, ContinuousOn f (Ioi 0) ∧ ∀ n, f (t n) = x n := by
  let u (n) := (t n : ℝ) / (1 + |x n|)
  have p (n) : 0 < u n := div_pos (pos n) (by positivity)
  have l : Tendsto (fun n => (t n : ℝ)) atTop (𝓝 0) :=
    (continuous_subtype_val.tendsto _).comp lim
  have b : Tendsto u atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds l (fun n => (p n).le) (fun n =>
      div_le_self (t n).prop.1 (le_add_of_nonneg_right (abs_nonneg _)))
  obtain ⟨v,-,e,vp⟩ := interpolate_pos h pos lim b p
  have a : Tendsto (fun n => x n * u n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l
      (fun n => abs_nonneg _) (fun n => ?_)
    change |x n * u n| ≤ (t n : ℝ)
    rw [abs_mul,abs_of_pos (p n),show u n = (t n : ℝ) / (1 + |x n|) from rfl,← mul_div_assoc,
      div_le_iff₀ (by positivity)]
    nlinarith [(t n).prop.1]
  obtain ⟨w,-,r⟩ := interpolate_real h pos lim a
  exact ⟨fun i => w i / v i,w.continuous.continuousOn.div v.continuous.continuousOn
    (fun i hi => (vp i hi).ne'),fun n => by beta_reduce; rw [e,r,mul_div_cancel_right₀ _ (p n).ne']⟩

end JSP1045.Prym.Fan
#print axioms JSP1045.Prym.Fan.interpolate_free
