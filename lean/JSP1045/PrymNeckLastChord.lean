import JSP1045.PrymNeckChord

noncomputable section
namespace JSP1045.Prym.Neck
open Filter Topology Metric Set
open scoped unitInterval
local notation "D" => ℂ × ℂ
local notation "𝓕" => 𝓝[>] (0:ℝ)

attribute [local irreducible] lineValue
set_option maxHeartbeats 260000
theorem last_chord {w : D → ℂ} {R : ℝ} (hw : ContinuousOn w (ball 0 R))
    {u v : ℝ × I → ℂ} (hu : ContinuousAt u (0,1)) (hv : ContinuousAt v (0,1))
    (eu : ‖u (0,1)‖ < R) (ev : ‖v (0,1)‖ < R) :
    Tendsto (fun ε : ℝ => lineValue w (u (ε,1)) (v (ε,1)) ((ε:ℂ)^2))
      𝓕 (𝓝 (lineValue w (u (0,1)) (v (0,1)) 0)) ∧
    ∀ᶠ ε : ℝ in 𝓕, ‖u (ε,1)‖ < R ∧ ‖v (ε,1)‖ < R ∧ ‖(ε:ℂ)^2‖ < R := by
  have z : Tendsto (fun ε : ℝ => (ε,(1:I))) 𝓕 (𝓝 (0,1)) :=
    (tendsto_id.prodMk_nhds tendsto_const_nhds).mono_left nhdsWithin_le_nhds
  have t : Tendsto (fun ε : ℝ => (ε:ℂ)^2) 𝓕 (𝓝 0) := by
    simpa using ((Complex.continuous_ofReal.tendsto (0:ℝ)).pow 2).mono_left
      (show 𝓕 ≤ 𝓝 (0:ℝ) from nhdsWithin_le_nhds)
  have zero : ‖(0:ℂ)‖ < R := by rw [norm_zero];exact (norm_nonneg _).trans_lt eu
  have left := hu.tendsto.comp z
  have right := hv.tendsto.comp z
  have lim := (line_cont hw eu ev zero).tendsto.comp ((left.prodMk_nhds right).prodMk_nhds t)
  exact ⟨lim,
    (left.norm.eventually (eventually_lt_nhds eu)).and
      ((right.norm.eventually (eventually_lt_nhds ev)).and
        (t.norm.eventually (eventually_lt_nhds zero)))⟩

end JSP1045.Prym.Neck
#print axioms JSP1045.Prym.Neck.last_chord
