import JSP1045.PrymNeckHalf

/-! Separate the exact logarithmic contribution of a node residue.
Radial halves in interchanged coordinates have the same orientation
after reversing one path and replacing dx/x by -dy/y. -/
noncomputable section
set_option maxHeartbeats 300000
namespace JSP1045.Prym.Neck
open Set Filter Topology MeasureTheory Metric
variable {R : ℝ} {u : ℂ × ℂ → ℂ} {C : ℝ}

def value (u : ℂ × ℂ → ℂ) (ε R : ℝ) := ∫ x in ε..R, radial u ε x
def tail (u : ℂ × ℂ → ℂ) := fun z => u z - u 0

lemma split (c : ContinuousOn u (closedBall 0 R)) {ε : ℝ} (he : 0 < ε) (h : ε ≤ R) :
    value u ε R - u 0 * Real.log (R / ε) = value (tail u) ε R := by
  have ne (x) (hx : x ∈ Icc ε R) : (x : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (he.trans_le hx.1).ne'
  have d : ContinuousOn (pt ε) (Icc ε R) := by
    apply Complex.continuous_ofReal.continuousOn.prodMk
    exact Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.div continuousOn_id
      (fun x hx => (he.trans_le hx.1).ne'))
  have mp : MapsTo (pt ε) (Icc ε R) (closedBall 0 R) := by
    intro x hx
    rw [mem_closedBall_zero_iff]
    rcases hx.1.eq_or_lt with rfl | e
    · simpa [pt, sq,he.ne',Prod.norm_def,abs_of_pos he] using h
    rw [radius he.le e]
    exact hx.2
  have a : ContinuousOn (radial u ε) (Icc ε R) :=
    (c.comp d mp).div Complex.continuous_ofReal.continuousOn ne
  have b : ContinuousOn (fun x : ℝ => u 0 * (↑(x⁻¹) : ℂ)) (Icc ε R) := by
    simp_rw [Complex.ofReal_inv]
    exact continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.inv₀ ne)
  rw [← uIcc_of_le h] at a b
  rw [value,value,← integral_inv_of_pos he (he.trans_le h),← intervalIntegral.integral_ofReal,
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub
      a.intervalIntegrable b.intervalIntegrable]
  simp only [radial,tail,sub_mul,Complex.ofReal_inv,div_eq_mul_inv]

theorem finite_part (r : 0 < R) (c : ContinuousOn u (closedBall 0 R)) (pos : 0 ≤ C)
    (b : ∀ z ∈ closedBall (0 : ℂ × ℂ) R, ‖u z - u 0‖ ≤ C * ‖z‖) :
    Tendsto (fun ε => value u ε R - u 0 * Real.log (R / ε)) (𝓝[>] (0 : ℝ))
      (𝓝 (value (tail u) 0 R)) := by
  apply (half r (u := tail u) (c.sub continuousOn_const) pos b).congr'
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds r).filter_mono nhdsWithin_le_nhds]
    with ε he er
  exact (split c he er.le).symm

theorem cross (r : 0 < R) (c : ContinuousOn u (closedBall 0 R)) (pos : 0 ≤ C)
    (b : ∀ z ∈ closedBall (0 : ℂ × ℂ) R, ‖u z - u 0‖ ≤ C * ‖z‖) :
    Tendsto (fun ε => value u ε R + value (u ∘ Prod.swap) ε R - 2 * u 0 * Real.log (R / ε))
      (𝓝[>] (0 : ℝ)) (𝓝 (value (tail u) 0 R + value (tail (u ∘ Prod.swap)) 0 R)) := by
  have e (z : ℂ × ℂ) : ‖z.swap‖ = ‖z‖ := by simp [Prod.norm_def,max_comm]
  have s : MapsTo Prod.swap (closedBall (0 : ℂ × ℂ) R) (closedBall 0 R) := by
    intro z hz; rwa [mem_closedBall_zero_iff,e,← mem_closedBall_zero_iff]
  have d := finite_part r (c.comp continuous_swap.continuousOn s) pos
    (fun z hz => (b _ (s hz)).trans_eq (congrArg (C * ·) (e z)))
  exact ((finite_part r c pos b).add d).congr' (Eventually.of_forall fun ε => by
    change _ + (value _ _ _ - u 0 * _) = _
    ring)

end JSP1045.Prym.Neck
#print axioms JSP1045.Prym.Neck.cross
