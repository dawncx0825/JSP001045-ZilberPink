import JSP1045.PrymNeckAxisLine

/-! On the window with a zero leading form the trace is zero,
even when the window contains a pole of a different column. -/
noncomputable section
namespace JSP1045.Prym.Neck
open Set Filter Topology MeasureTheory
local notation "D" => ℂ × ℂ

theorem zero_line {w u : D → ℂ} {l r : ℂ}
    (hw : ∀ x ∈ Icc (0:ℝ) 1, w (chord l r 0 x) = 0) :
    lineValue (coeff w u) l r 0 = 0 := by
  unfold lineValue
  rw [← intervalIntegral.integral_zero (a := (0:ℝ)) (b := 1) (E := ℂ)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro x hx
  simp [coeff,hw x hx]

theorem Profile.half_zero {ι : Type} [Fintype ι] {k a d : D → ℂ} {b c : ι → D → ℂ}
    {u : D → ℂ} {r R : ℝ} (p : Profile (coeff (numerator k a d b c) u) R)
    (hr : 0 < r) (small : r ≤ R)
    (ha : ∀ x ∈ Icc (0:ℝ) r, a (x,0) = 0) :
    Tendsto (fun ε => value (regular (coeff (numerator k a d b c) u)) ε r)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h : a 0 = 0 := by change a ((0:ℂ),0) = 0; simpa using ha 0 ⟨le_rfl,hr.le⟩
  have v := p.axis_integral h hr small (fun _ => 0)
    (fun x hx => by rw [ha x (Ioc_subset_Icc_self hx),mul_zero,mul_zero])
  simpa using v

end JSP1045.Prym.Neck
#print axioms JSP1045.Prym.Neck.zero_line
#print axioms JSP1045.Prym.Neck.Profile.half_zero
