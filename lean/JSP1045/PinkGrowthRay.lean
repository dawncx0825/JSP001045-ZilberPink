import JSP1045.PinkGrowthHalf

/-! The maximum principle is stable under homogeneous polynomial tests.
Only the individual coordinate functions need polynomial growth. -/
noncomputable section
namespace JSP1045.PinkGrowth

structure Slow (f : ℂ → ℂ) : Prop where
  diff : ∀ z : ℂ, 0 ≤ z.re → DifferentiableAt ℂ f z
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∃ p : ℕ, ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ C * (1 + ‖z‖)^p

namespace Slow
variable {f g : ℂ → ℂ}

lemma max {M : ℝ} (h : Slow f) (hb : ∀ t : ℝ, ‖f (t * Complex.I)‖ ≤ M) : ‖f 1‖ ≤ M :=
  half_bound h.diff h.bound hb

lemma const (c : ℂ) : Slow (fun _ => c) :=
  ⟨fun _ _ => differentiableAt_const _,‖c‖,norm_nonneg _,0,fun _ _ => by simp⟩

lemma add (hf : Slow f) (hg : Slow g) : Slow (fun z => f z + g z) := by
  obtain ⟨C,c,p,b⟩ := hf.bound
  obtain ⟨D,d,q,t⟩ := hg.bound
  refine ⟨fun z h => (hf.diff z h).add (hg.diff z h),C+D,add_nonneg c d,p+q,fun z h => ?_⟩
  rw [add_mul]
  have u : 1 ≤ 1 + ‖z‖ := le_add_of_nonneg_right (norm_nonneg _)
  refine (norm_add_le ..).trans (add_le_add ((b z h).trans ?_) ((t z h).trans ?_))
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ u (Nat.le_add_right ..)) c
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ u (Nat.le_add_left ..)) d

lemma mul (hf : Slow f) (hg : Slow g) : Slow (fun z => f z * g z) := by
  obtain ⟨C,c,p,b⟩ := hf.bound
  obtain ⟨D,d,q,t⟩ := hg.bound
  refine ⟨fun z h => (hf.diff z h).mul (hg.diff z h),C*D,mul_nonneg c d,p+q,fun z h => ?_⟩
  rw [norm_mul,pow_add,mul_mul_mul_comm C D]
  exact mul_le_mul (b z h) (t z h) (norm_nonneg _) (by positivity)

lemma pow (hf : Slow f) (n : ℕ) : Slow (fun z => f z ^ n) := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => simp_rw [pow_succ]; exact ih.mul hf

variable {ι : Type} (s : Finset ι) {F : ι → ℂ → ℂ}

lemma sum (h : ∀ i, Slow (F i)) : Slow (fun z => ∑ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i s hi ih => simp_rw [Finset.sum_insert hi]; exact (h i).add ih

lemma prod (h : ∀ i, Slow (F i)) : Slow (fun z => ∏ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 1
  | @insert i s hi ih => simp_rw [Finset.prod_insert hi]; exact (h i).mul ih

end Slow
end JSP1045.PinkGrowth
