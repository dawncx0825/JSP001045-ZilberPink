import JSP1045.PrymLogFan

/-! The exponential interpolation extends continuously across time zero,
even when the two logarithms follow different branches. -/
noncomputable section
namespace JSP1045.Prym.Fan
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open Filter _root_.Topology Set
open scoped unitInterval

variable {u v : I → ℂ}

def middle (u v : I → ℂ) (s i : I) := mix s (u i) (v i)

lemma middle_cont (cu : ContinuousOn u (Ioi 0)) (cv : ContinuousOn v (Ioi 0)) :
    ContinuousOn (fun p : I × I => middle u v p.1 p.2) {p | 0 < p.2} :=
  ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).continuousOn.smul
    (cu.comp continuous_snd.continuousOn (fun _ h => h))).add
    ((continuous_subtype_val.comp continuous_fst).continuousOn.smul
      (cv.comp continuous_snd.continuousOn (fun _ h => h)))

lemma joint (cu : ContinuousOn u (Ioi 0)) (cv : ContinuousOn v (Ioi 0))
    (eu : Continuous (value u)) (ev : Continuous (value v)) :
    Continuous (fun p : I × I => value (middle u v p.1) p.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨s,i⟩
  rcases eq_or_lt_of_le (show 0 ≤ i from i.prop.1) with rfl|hi
  · rw [ContinuousAt]
    change Tendsto _ _ (𝓝 (value (middle u v s) 0))
    rw [show value (middle u v s) 0 = 0 from ite_eq_left rfl,tendsto_zero_iff_norm_tendsto_zero]
    have t := ((eu.norm.comp continuous_snd).max (ev.norm.comp continuous_snd)).tendsto (s,(0:I))
    have f : max ‖value u 0‖ ‖value v 0‖ = 0 := by simp [value]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun p : I × I => max ‖value u p.2‖ ‖value v p.2‖)
        (𝓝 (s,0)) (𝓝 0) from f ▸ t) (fun _ => norm_nonneg _) ?_
    intro p
    simp only [Function.comp_apply]
    rcases eq_or_lt_of_le (show 0 ≤ p.2 from p.2.prop.1) with hp|hp
    · simp [← hp,value]
    rw [value_pos _ hp,value_pos _ hp,value_pos _ hp]
    exact norm_mix _ _ _
  have o : IsOpen {p : I × I | 0 < p.2} := isOpen_lt continuous_const continuous_snd
  apply (Puiseux.continuous_q.continuousAt.comp (o.continuousOn_iff.mp
    (middle_cont cu cv) (show (s,i) ∈ _ from hi))).congr
  filter_upwards [o.mem_nhds (show (s,i) ∈ _ from hi)] with p hp using (value_pos _ hp).symm

end JSP1045.Prym.Fan
#print axioms JSP1045.Prym.Fan.joint
