import JSP1045.PrymNeckQuotient

/-! Cancelling a deck-odd parameter on a smooth fibre. At either
ramification point the comparison follows by taking a limit on the
same fibre, without requiring an extension of the form to t = 0. -/
noncomputable section
set_option maxHeartbeats 320000
namespace JSP1045.Prym.Neck
open Set Filter Topology Metric
local notation "B" => ℂ × ℂ

def level (t : ℂ) := {z : B | z.1 * z.2 = t}

lemma approach_branch {z : B} {t : ℂ} (hz : z ∈ level t) (nt : t ≠ 0) (e : z.1 = z.2) :
    ∃ f : ℝ → B, Tendsto f (𝓝[>] 1) (𝓝[level t] z) ∧
      ∀ᶠ r in 𝓝[>] (1 : ℝ), (f r).1 ≠ (f r).2 := by
  let f := fun r : ℝ => ((r:ℂ)*z.1,z.2/(r:ℂ))
  have c : ContinuousAt f 1 :=
    (Complex.continuous_ofReal.continuousAt.mul continuousAt_const).prodMk
      (continuousAt_const.div Complex.continuous_ofReal.continuousAt (by simp))
  have h : Tendsto f (𝓝[>] 1) (𝓝 z) := by
    rw [← show f 1 = z by simp [f]]
    exact c.tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨f,tendsto_nhdsWithin_iff.mpr ⟨h,?_⟩,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have nr : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hr).ne'
    change (r:ℂ)*z.1 * (z.2 / (r:ℂ)) = t
    rw [← mul_div_assoc,mul_assoc,mul_div_cancel_left₀ _ nr]
    exact hz
  filter_upwards [self_mem_nhdsWithin] with r hr
  have nr : 0 < r := zero_lt_one.trans hr
  have nz : z.2 ≠ 0 := right_ne_zero_of_mul (show z.1*z.2 ≠ 0 from
    (show z.1*z.2 = t from hz).symm ▸ nt)
  change (r:ℂ)*z.1 ≠ z.2 / (r:ℂ)
  rw [e,ne_eq,eq_div_iff (Complex.ofReal_ne_zero.mpr nr.ne'),mul_right_comm]
  intro eq
  have q := mul_right_cancel₀ nz (eq.trans (one_mul z.2).symm)
  have q' : r*r = 1 := by exact_mod_cast q
  exact (one_lt_mul_of_lt_of_le hr (le_of_lt hr)).ne q'.symm

theorem branch_value {t : ℂ} (nt : t ≠ 0) {z : B} (hz : z ∈ level t)
    {A m : B → ℂ} (a : AnalyticAt ℂ A z) (b : AnalyticAt ℂ A z.swap)
    (cm : ContinuousWithinAt m (level t) z)
    (eq : ∀ᶠ w in 𝓝[level t] z,
      (w.1-w.2) * m w = w.1 * A w - w.2 * A w.swap) :
    m z = regular A z := by
  have cancel (w : B) (h : w.1 ≠ w.2)
      (q : (w.1-w.2) * m w = w.1 * A w - w.2 * A w.swap) : m w = regular A w :=
    mul_left_cancel₀ (sub_ne_zero.mpr h) (q.trans (regular_eq A w).symm)
  by_cases e : z.1 = z.2
  · obtain ⟨f,h,g⟩ := approach_branch hz nt e
    apply tendsto_nhds_unique_of_eventuallyEq (cm.tendsto.comp h)
      ((regular_continuous a b).continuousWithinAt.tendsto.comp h)
    filter_upwards [g,h.eventually eq] with r hr k
    exact cancel _ hr k
  exact cancel _ e (eq.self_of_nhdsWithin hz)

end JSP1045.Prym.Neck
#print axioms JSP1045.Prym.Neck.branch_value
