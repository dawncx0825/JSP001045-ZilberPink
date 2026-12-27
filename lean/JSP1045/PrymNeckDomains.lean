import JSP1045.PrymNeckPrimitive

/-! Uniform domains on which a single chart computes each integral.
In particular the angular arc is allowed to wind any number of times. -/
noncomputable section
namespace JSP1045.Prym.Neck
open Filter Topology Metric Set MeasureTheory
local notation "D" => ℂ × ℂ
variable {A : D → ℂ} {ε R r : ℝ}

lemma half_range (he : 0 < ε) (er : ε ≤ r) (hr : r ≤ R) {x : ℝ} (hx : x ∈ uIcc ε r) :
    0 < x ∧ pt ε x ∈ closedBall 0 R ∧ pt ε x ∈ level ((ε:ℂ)^2) := by
  rw [uIcc_of_le er] at hx
  have p := he.trans_le hx.1
  refine ⟨p,?_,radial_time ε x p.ne'⟩
  rw [mem_closedBall_zero_iff]
  rcases hx.1.eq_or_lt with h | h
  · subst x
    simpa [pt,sq,he.ne',Prod.norm_def,abs_of_pos he] using er.trans hr
  rw [radius he.le h]
  exact hx.2.trans hr

lemma middle_range (he : 0 < ε) (er : ε ≤ R) (x : ℝ) :
    mid ε x ∈ closedBall 0 R ∧ mid ε x ∈ level ((ε:ℂ)^2) := by
  exact ⟨by rw [mem_closedBall_zero_iff,mid_norm,abs_of_pos he];exact er,mid_time ε x⟩

lemma Profile.half_integrable (h : Profile A R) (he : 0 < ε) (er : ε ≤ r) (hr : r ≤ R) :
    IntervalIntegrable (radial (regular A) ε) volume ε r := by
  apply ContinuousOn.intervalIntegrable
  exact (h.reg.comp (fun x hx => (radial_speed ε x (half_range he er hr hx).1.ne').continuousAt.continuousWithinAt)
    (fun x hx => (half_range he er hr hx).2.1)).div Complex.continuous_ofReal.continuousOn
      (fun x hx => Complex.ofReal_ne_zero.mpr (half_range he er hr hx).1.ne')

lemma Profile.middle_integrable (h : Profile A R) (he : 0 < ε) (er : ε ≤ R) (a b : ℝ) :
    IntervalIntegrable (fun θ => regular A (mid ε θ) * Complex.I) volume a b := by
  have co : Continuous (mid ε) := continuous_iff_continuousAt.mpr fun t => (circle_speed ε t).continuousAt
  exact ((h.reg.comp co.continuousOn
    (fun x _ => (middle_range he er x).1)).mul continuousOn_const).intervalIntegrable

end JSP1045.Prym.Neck
#print axioms JSP1045.Prym.Neck.Profile.half_integrable
#print axioms JSP1045.Prym.Neck.Profile.middle_integrable
