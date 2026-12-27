import JSP1045.PrymTailExact

/-! Convex interpolation of logarithms with arbitrary winding. Although
the logarithms need not be bounded, their exponentials extend jointly
to the closed square, uniformly along the interpolation direction. -/
noncomputable section
set_option maxHeartbeats 160000
namespace JSP1045.Prym.Fan
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open Filter _root_.Topology Set
open scoped unitInterval Real

def mix {E : Type} [Add E] [SMul ℝ E] (s : I) (x y : E) :=
  (1 - (s:ℝ)) • x + (s:ℝ) • y

@[simp] lemma mix_zero {E : Type} [AddCommGroup E] [Module ℝ E] (x y : E) :
    mix 0 x y = x := by simp [mix]
@[simp] lemma mix_one {E : Type} [AddCommGroup E] [Module ℝ E] (x y : E) :
    mix 1 x y = y := by simp [mix]
@[simp] lemma mix_same {E : Type} [AddCommGroup E] [Module ℝ E] (s : I) (x : E) :
    mix s x x = x := by rw [mix,← add_smul,sub_add_cancel,one_smul]

lemma norm_mix (s : I) (x y : ℂ) :
    ‖Puiseux.q (mix s x y)‖ ≤ max ‖Puiseux.q x‖ ‖Puiseux.q y‖ := by
  have sm (a : ℝ) (w : ℂ) : (a • w).im = a * w.im := RCLike.smul_im a w
  simp only [Puiseux.norm_q,mix,Complex.add_im,sm]
  have p : -2 * π ≤ 0 := by linarith [Real.pi_pos]
  rcases le_total x.im y.im with h | h
  · apply le_trans _ (le_max_left _ _)
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonpos_left (by nlinarith [mul_nonneg s.2.1 (sub_nonneg.mpr h)])
      (by linarith)
  apply le_trans _ (le_max_right _ _)
  rw [Real.exp_le_exp]
  exact mul_le_mul_of_nonpos_left (by nlinarith [mul_nonneg (sub_nonneg.mpr s.2.2) (sub_nonneg.mpr h)]) (by linarith)

def value (z : I → ℂ) (i : I) := if i = 0 then (0:ℂ) else Puiseux.q (z i)

lemma value_pos (z : I → ℂ) {i : I} (h : 0 < i) : value z i = Puiseux.q (z i) :=
  ite_eq_right h.ne'

lemma extend {E : Type} [TopologicalSpace E] {f : I → E}
    (c : ContinuousOn f (Ioi 0)) (l : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun i => ?_
  rcases eq_or_lt_of_le (show 0 ≤ i from i.prop.1) with rfl|hi
  · rw [← continuousWithinAt_compl_self,show ({(0:I)} : Set I)ᶜ = Ioi 0 by
      ext t
      change t ≠ 0 ↔ 0 < t
      exact ⟨fun h => lt_of_le_of_ne t.prop.1 h.symm,fun h => h.ne'⟩]
    exact l
  exact isOpen_Ioi.continuousOn_iff.mp c hi

lemma value_cont {z : I → ℂ} (c : ContinuousOn z (Ioi 0))
    (l : Tendsto (Puiseux.q ∘ z) (𝓝[>] 0) (𝓝 0)) : Continuous (value z) := by
  apply extend
  · exact (Puiseux.continuous_q.comp_continuousOn c).congr (fun _ hi => value_pos _ hi)
  rw [show value z 0 = 0 from ite_eq_left rfl]
  exact l.congr' (eventually_mem_nhdsWithin.mono fun i hi => (value_pos _ hi).symm)

end JSP1045.Prym.Fan
#print axioms JSP1045.Prym.Fan.value_cont
