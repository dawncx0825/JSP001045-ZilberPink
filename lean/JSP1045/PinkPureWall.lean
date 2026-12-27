import JSP1045.PinkPureDisk
import JSP1045.PinkPureLower

/-! On a strip the product of moduli controls compactness. A coordinate
of maximal height becomes negligible after dilating by a factor larger
than the number of punctures times the prescribed order. -/
noncomputable section
namespace JSP1045.PinkBridge.Disk
open Filter Topology Set
variable {κ : Type} [Fintype κ] [DecidableEq κ] (b : Finset κ)

def strip : Set (κ → ℂ) := {z | z ∈ core b ∧ ∀ i ∈ b, (z i).re = 0}

def wall (i : κ) : Set (κ → ℂ) :=
  {z | z ∈ strip b ∧ ∀ j ∈ b, (z j).im ≤ (z i).im}

theorem strip_cover (ne : b.Nonempty) (z : κ → ℂ) (hz : z ∈ strip b) :
    ∃ i ∈ b, z ∈ wall b i := by
  obtain ⟨i,hi,d⟩ := b.exists_max_image (fun j => (z j).im) ne
  exact ⟨i,hi,hz,d⟩

lemma core_closed : IsClosed (core b) := by
  simp only [core,ofPred_forall]
  apply isClosed_iInter
  intro i
  by_cases h : i ∈ b
  · simp only [ite_eq_left h]
    exact isClosed_le continuous_const (Complex.continuous_im.comp (continuous_apply i))
  · simp only [ite_eq_right h]
    exact isClosed_le (continuous_apply i).norm continuous_const

lemma strip_closed : IsClosed (strip b) := by
  refine (core_closed b).inter (s₂ := {z : κ → ℂ | ∀ i ∈ b, (z i).re = 0}) ?_
  simp only [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (Complex.continuous_re.comp (continuous_apply i)) continuous_const

lemma radius_continuous : Continuous (fun z => Rotation.radius b (q b z)) := by
  unfold Rotation.radius
  apply continuous_finsetProd
  intro i hi
  simp only [q,ite_eq_left hi]
  fun_prop

lemma strip_bound (c : ℝ) (hc : 0 < c) (z : κ → ℂ) (hz : z ∈ strip b)
    (t : c ≤ Rotation.radius b (q b z)) :
    ‖z‖ ≤ max 1 (-Real.log c / (2 * Real.pi)) := by
  apply (pi_norm_le_iff_of_nonneg (le_max_of_le_left zero_le_one)).mpr
  intro i
  by_cases h : i ∈ b
  · have a := t.trans (Rotation.radius_active (Finset.singleton_subset_iff.mpr h) _)
    rw [Finset.prod_singleton,q,ite_eq_left h,norm_exp,← Real.log_le_iff_le_exp hc] at a
    have u : 0 ≤ (z i).im := by simpa only [ite_eq_left h] using hz.1 i
    apply le_max_of_le_right
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    rw [hz.2 i h,abs_zero,zero_add,abs_of_nonneg u,
      le_div_iff₀' (show 0 < 2 * Real.pi by positivity)]
    linarith
  · apply le_max_of_le_left
    simpa only [ite_eq_right h] using hz.1 i

theorem compact_strip (c : ℝ) (hc : 0 < c) :
    IsCompact {z | z ∈ strip b ∧ c ≤ Rotation.radius b (q b z)} := by
  refine (isCompact_closedBall (0 : κ → ℂ) (max 1 (-Real.log c / (2 * Real.pi)))).of_isClosed_subset
    ((strip_closed b).inter (isClosed_le continuous_const (radius_continuous b))) ?_
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right]
  exact strip_bound b c hc z hz.1 hz.2

lemma radius_eq (z : κ → ℂ) (hz : z ∈ core b) :
    Rotation.radius b (q b z) = Real.exp (-(2 * Real.pi * ∑ j ∈ b, (z j).im)) := by
  rw [Rotation.radius,Finset.mul_sum,← Finset.sum_neg_distrib,Real.exp_sum]
  apply Finset.prod_congr rfl
  intro j hj
  have p : 0 ≤ (z j).im := by simpa only [ite_eq_left hj] using hz j
  rw [q,ite_eq_left hj,norm_exp,min_eq_left]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

lemma shift_core (a : κ → ℝ) (z : κ → ℂ) (hz : z ∈ core b) :
    z + shift b a ∈ core b := by
  intro i
  by_cases h : i ∈ b <;> simpa [h,shift] using hz i

lemma scale_nonneg_core {R : ℝ} (r : 0 ≤ R) (z : κ → ℂ) (hz : z ∈ core b) :
    scale b R z ∈ core b := by
  intro i
  by_cases h : i ∈ b
  · have p : 0 ≤ (z i).im := by simpa only [ite_eq_left h] using hz i
    simp only [scale,ite_eq_left h,Complex.smul_im,smul_eq_mul]
    exact mul_nonneg r p
  · simpa only [scale,ite_eq_right h] using hz i

lemma wall_power (i : κ) (hi : i ∈ b) (m : ℕ) {R : ℝ}
    (l : (b.card:ℝ) * (m + 1) ≤ R) (z : κ → ℂ) (hz : z ∈ wall b i) :
    ‖q b (scale b R z) i‖ ≤ Rotation.radius b (q b z) ^ (m + 1) := by
  rw [q,ite_eq_left hi,norm_exp,scale,ite_eq_left hi,Complex.smul_im,smul_eq_mul,
    radius_eq b z hz.1.1,← Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_add,Nat.cast_one]
  have p : 0 ≤ (z i).im := by simpa only [ite_eq_left hi] using hz.1.1 i
  have a : ∑ j ∈ b, (z j).im ≤ (b.card:ℝ) * (z i).im := by
    simpa using Finset.sum_le_sum hz.2
  have t : ((m:ℝ) + 1) * ∑ j ∈ b, (z j).im ≤ R * (z i).im := by
    refine (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ (m:ℝ) + 1)).trans ?_
    rw [← mul_assoc,mul_comm _ (b.card:ℝ)]
    exact mul_le_mul_of_nonneg_right l p
  convert neg_le_neg (mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ 2 * Real.pi)) using 1
  ring

lemma single_dist (i : κ) (hi : i ∈ b) (w : κ → ℂ) (t : ℝ) :
    dist (q b w) (q b (w + shift b (Pi.single i t))) ≤ 2 * ‖q b w i‖ := by
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  rw [Pi.sub_apply]
  by_cases h : j = i
  · subst j
    have eq : ‖q b (w + shift b (Pi.single i t)) i‖ = ‖q b w i‖ := by
      simp only [q,ite_eq_left hi,norm_exp,Pi.add_apply,Complex.add_im,shift,Complex.ofReal_im,
        add_zero]
    exact (norm_sub_le ..).trans_eq (by rw [eq,two_mul])
  · simp [q,shift,Pi.single_eq_of_ne h,two_mul]

theorem wall_estimate (i : κ) (hi : i ∈ b) {F : (κ → ℂ) → ℂ}
    (h : ∀ x ∈ Metric.closedBall 0 1, AnalyticAt ℂ F x)
    (m : ℕ) {R : ℝ} (r : 1 ≤ R) (l : (b.card:ℝ) * (m + 1) ≤ R) :
    ∃ A : ℝ, 0 < A ∧ ∀ z ∈ wall b i, ∀ t : ℝ,
      ‖F (q b (scale b R z)) - F (q b (scale b R z + shift b (Pi.single i t)))‖ ≤
        A * Rotation.radius b (q b z) ^ (m + 1) := by
  have ll : LocallyLipschitzOn (Metric.closedBall 0 1) F := by
    intro w hw
    obtain ⟨C,s,hs,d⟩ := (h w hw).hasStrictFDerivAt.exists_lipschitzOnWith
    exact ⟨C,s,mem_nhdsWithin_of_mem_nhds hs,d⟩
  obtain ⟨L,d⟩ := ll.exists_lipschitzOnWith_of_compact (isCompact_closedBall ..)
  refine ⟨(L:ℝ) * 2 + 1,by positivity,fun z hz t => ?_⟩
  have p := scale_nonneg_core b (zero_le_one.trans r) z hz.1.1
  rw [← dist_eq_norm]
  apply (d.dist_le_mul _ (q_mem b _ p).1 _ (q_mem b _ (shift_core b _ _ p)).1).trans
  refine (mul_le_mul_of_nonneg_left (single_dist b i hi _ t) L.coe_nonneg).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul (le_add_of_nonneg_right zero_le_one) (wall_power b i hi m l z hz)
    (norm_nonneg _) (by positivity)

end JSP1045.PinkBridge.Disk
#print axioms JSP1045.PinkBridge.Disk.compact_strip
#print axioms JSP1045.PinkBridge.Disk.wall_estimate
