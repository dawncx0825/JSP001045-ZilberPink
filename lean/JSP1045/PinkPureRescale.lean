import JSP1045.PinkPureDisk

/-! Uniform reparametrization of a polynomially bounded chart by a
positive real period on the active half-planes. -/
noncomputable section
namespace JSP1045.PinkBridge.Disk
open OAI.AlgebraicGeometry.ZilberPink.PurePeriod
open Filter Topology Set
variable {κ : Type} [Fintype κ] [DecidableEq κ] (b : Finset κ) {d ε : ℝ}

lemma scale_shift (d : ℝ) (z : κ → ℂ) (a : κ → ℝ) :
    scale b d (z + shift b a) = scale b d z + shift b (d • a) := by
  funext i
  by_cases h : i ∈ b <;> simp [scale,shift,h,smul_add,Complex.real_smul]

lemma scale_scale (d e : ℝ) (z : κ → ℂ) :
    scale b d (scale b e z) = scale b (d*e) z := by
  funext i
  by_cases h : i ∈ b <;> simp [scale,h,mul_assoc]

lemma scale_an (d : ℝ) (z : κ → ℂ) : AnalyticAt ℂ (scale b d) z := by
  apply analyticAt_pi_iff.mpr
  intro i
  have h := analyticAt_pi_iff.mp (show AnalyticAt ℂ id z from analyticAt_id) i
  by_cases hi : i ∈ b
  · simp only [scale,if_pos hi,Complex.real_smul]
    exact analyticAt_const.mul h
  simp only [scale,if_neg hi]; exact h

lemma scale_core (hd : 0 < d) {z : κ → ℂ} (hz : z ∈ core b) :
    scale b d z ∈ core b := by
  intro i
  have q := hz i
  by_cases h : i ∈ b <;> simp only [scale,h,if_true,if_false,Complex.smul_im,smul_eq_mul] at q ⊢
  · exact mul_nonneg hd.le q
  exact q

lemma core_zone (h : 0 < ε) : core b ⊆ zone b ε := by
  intro z hz i
  have q := hz i
  split at q <;> simp only [*,if_true,if_false] <;> linarith

lemma shift_zone {z : κ → ℂ} (hz : z ∈ zone b ε) (a : κ → ℝ) :
    z + shift b a ∈ zone b ε := by
  intro i
  by_cases h : i ∈ b <;> simpa [shift,h] using hz i

def width (d ε : ℝ) := min ε (ε/d)

lemma width_pos (hd : 0 < d) (e : 0 < ε) : 0 < width d ε := lt_min e (div_pos e hd)

lemma scale_zone (hd : 0 < d) {z : κ → ℂ} (hz : z ∈ zone b (width d ε)) :
    scale b d z ∈ zone b ε := by
  intro i
  have a := hz i
  by_cases t : i ∈ b
  · simp only [scale,if_pos t,Complex.smul_im,smul_eq_mul] at a ⊢
    rw [mul_comm,← div_lt_iff₀ hd,neg_div]
    exact lt_of_le_of_lt (neg_le_neg (min_le_right ..)) a
  simp only [scale,if_neg t] at a ⊢
  exact a.trans_le (add_le_add le_rfl (min_le_left ..))

lemma scale_soft (d : ℝ) {l : Filter (κ → ℂ)} :
    Soft l (fun z => 2 + ‖z‖) (scale b d) := by
  apply Soft.pi
  intro i
  have a : Soft l (fun z => 2 + ‖z‖) (fun z => z i) :=
    Soft.self.of_le (.of_forall fun z => (norm_le_pi_norm z i).trans (le_add_of_nonneg_left (by norm_num)))
  by_cases h : i ∈ b
  · simp only [scale,if_pos h,Complex.real_smul]
    exact (Soft.const _).mul a
  simpa only [scale,if_neg h] using a

end JSP1045.PinkBridge.Disk
#print axioms JSP1045.PinkBridge.Disk.scale_soft
