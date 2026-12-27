import JSP1045.PrymNeckTrace
import JSP1045.PrymNeckZeroLine

/-! Uniform vanishing for both types of arcs, given just a germ on
the central projected disk. No smallness hypothesis is made on the
higher-order terms of the pencil. -/
noncomputable section
namespace JSP1045.Prym.Neck
open Set Filter Topology Metric
local notation "D" => ℂ × ℂ
local notation "𝓕" => 𝓝[>] (0:ℝ)
variable {R r : ℝ} {l m : ℂ} {v a u y : D → ℂ}

theorem shrink_disk {P : D → Prop} (h : ∀ᶠ z in 𝓝 (0:D), P z) :
    ∀ᶠ R in 𝓕, ∀ z ∈ ball (0:D) R, P z := by
  obtain ⟨δ,pos,sub⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [(eventually_lt_nhds pos).filter_mono nhdsWithin_le_nhds] with R hR
  exact fun _ hz => sub (ball_subset_ball hR.le hz)

theorem zero_central_line (h : ∀ z ∈ ball (0:D) R, a z = 0)
    (e : ∀ z : D, z.2 = 0 → v z = a z / y z) (hl : ‖l‖ < R) (hm : ‖m‖ < R) :
    lineValue (coeff v u) l m 0 = 0 := by
  have hz : ‖(0:ℂ)‖ < R := by rw [norm_zero]; exact (norm_nonneg _).trans_lt hl
  apply zero_line
  intro x hx
  rw [e _ rfl,h _ (chord_in hl hm hz hx),zero_div]

theorem Profile.zero_central_half {ι : Type} [Fintype ι]
    {k d : D → ℂ} {b c : ι → D → ℂ} (p : Profile (coeff (numerator k a d b c) u) R)
    (h : ∀ z ∈ ball (0:D) R, a z = 0) (hr : 0 < r) (sr : r < R) :
    Tendsto (fun ε => value (regular (coeff (numerator k a d b c) u)) ε r) 𝓕 (𝓝 0) :=
  p.half_zero hr sr.le (fun _ hx => h _ (axis_ball sr hx))

end JSP1045.Prym.Neck
#print axioms JSP1045.Prym.Neck.zero_central_line
#print axioms JSP1045.Prym.Neck.Profile.zero_central_half
