import JSP1045.PinkPureSeparate

/-! Exponential coordinates on a product of half-planes and discs. -/
noncomputable section
namespace JSP1045.PinkBridge.Disk
open OAI.AlgebraicGeometry.ZilberPink.PurePeriod
open Filter Topology Set
variable {κ : Type} [Fintype κ] [DecidableEq κ] (b : Finset κ)

def core : Set (κ → ℂ) :=
  {z | ∀ i, if i ∈ b then 0 ≤ (z i).im else ‖z i‖ ≤ 1}

def zone (ε : ℝ) : Set (κ → ℂ) :=
  {z | ∀ i, if i ∈ b then -ε < (z i).im else ‖z i‖ < 1 + ε}

def shift (a : κ → ℝ) (i : κ) : ℂ := if i ∈ b then a i else 0

def scale (d : ℝ) (z : κ → ℂ) (i : κ) : ℂ := if i ∈ b then d • z i else z i

def q (z : κ → ℂ) (i : κ) : ℂ :=
  if i ∈ b then Complex.exp (2 * Real.pi * Complex.I * z i) else z i

def box (ε : ℝ) : Set (κ → ℂ) :=
  {z | ∀ i, ‖z i‖ < if i ∈ b then Real.exp (2 * Real.pi * ε) else 1 + ε}

def unroll (z : κ → ℂ) (i : κ) : ℂ :=
  if i ∈ b then Complex.log (z i) / (2 * Real.pi * Complex.I) else z i

lemma period_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero

lemma norm_exp (z : ℂ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * z)‖ = Real.exp (-(2 * Real.pi * z.im)) := by
  rw [Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]

theorem q_mem (z : κ → ℂ) (hz : z ∈ core b) :
    q b z ∈ Metric.closedBall 0 1 ∩ away b := by
  refine ⟨?_,fun i hi => by simp [q,hi,Complex.exp_ne_zero]⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  by_cases h : i ∈ b
  · have u : 0 ≤ (z i).im := by simpa only [ite_eq_left h] using hz i
    rw [q,ite_eq_left h,norm_exp,Real.exp_le_one_iff]
    exact neg_nonpos.mpr (by positivity)
  · simpa only [q,ite_eq_right h] using hz i

variable {ε : ℝ}

lemma box_open : IsOpen (box b ε) := by
  simp only [box,ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i).norm continuous_const

lemma box_mem (e : 0 < ε) (y : κ → ℂ) (hy : y ∈ Metric.closedBall 0 1) :
    y ∈ box b ε := by
  rw [Metric.mem_closedBall,dist_zero_right] at hy
  intro i
  refine ((norm_le_pi_norm y i).trans hy).trans_lt ?_
  split
  · exact Real.one_lt_exp_iff.mpr (by positivity)
  · exact lt_add_of_pos_right _ e

lemma q_unroll (z : κ → ℂ) (hz : z ∈ away b) : q b (unroll b z) = z := by
  funext i
  by_cases h : i ∈ b
  · simp only [q,unroll,ite_eq_left h,mul_div_cancel₀ _ period_ne,Complex.exp_log (hz i h)]
  · simp [q,unroll,h]

lemma q_box (z : κ → ℂ) : q b z ∈ box b ε ↔ z ∈ zone b ε := by
  simp only [zone,box,mem_ofPred_eq]
  apply forall_congr'
  intro i
  by_cases h : i ∈ b
  · simp only [q,ite_eq_left h,norm_exp,Real.exp_lt_exp]
    rw [← mul_neg,mul_lt_mul_iff_right₀ (show 0 < 2 * Real.pi by positivity)]
    constructor <;> intro h₁ <;> linarith
  · simp [q,h]

theorem surj (e : 0 < ε) (y : κ → ℂ) (hy : y ∈ Metric.closedBall 0 1) :
    ∀ᶠ z in 𝓝[away b] y, ∃ x ∈ zone b ε, q b x = z := by
  filter_upwards [eventually_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds ((box_open b).mem_nhds (box_mem b e y hy))] with z hz hu
  exact ⟨_,(q_box b _).mp (by rw [q_unroll b z hz]; exact hu),q_unroll b z hz⟩

end JSP1045.PinkBridge.Disk
#print axioms JSP1045.PinkBridge.Disk.q_mem
#print axioms JSP1045.PinkBridge.Disk.surj
