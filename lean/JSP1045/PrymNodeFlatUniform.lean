import JSP1045.PrymNodeFlatRead
import JSP1045.PrymNeckInvariant

/-! One ordinary integration disk works for every sufficiently small
nonzero time, even though the lifted curve is punctured. -/
noncomputable section
set_option maxHeartbeats 320000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme Filter Topology Function Metric
open OAI.NumberTheory.Transcendence LogFam LogSch Analytic
open Neck
local notation "D" => ℂ × ℂ
variable {S : Scheme.{0}} {Y : SFT S} {b : ℂ → S.pt ℂ}
    {g : D → Y.X.pt ℂ} {m : (omega Y).Raw} {R T : D → ℂ} {y r s : Y.X.Raw}

def ReadsFlat (Y : SFT S) (g : D → Y.X.pt ℂ) (b : ℂ → S.pt ℂ)
    (m : (omega Y).Raw) (R T : D → ℂ) (y r s : Y.X.Raw) : Prop :=
  AnalyticAt ℂ R 0 ∧ AnalyticAt ℂ T 0 ∧
  ∀ᶠ z in 𝓝 (0:D), z.2 ≠ 0 →
    HolAt g z ∧ Y.π.pt (g z) = b z.2 ∧
    (g z).eval y ≠ 0 ∧ (g z).eval y * R z = (g z).eval r ∧ T z = (g z).eval s ∧
    Y.X.RegAt (g z).support s ∧
    y (g z).support • m (g z).support =
      r (g z).support • ((od Y).stalk (g z).support).dx (s (g z).support)

theorem ReadsFlat.uniform (h : ReadsFlat Y g b m R T y r s) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ContinuousOn (coeff R T) (ball 0 δ) ∧
      ∀ z ∈ ball (0:D) δ, z.2 ≠ 0 → FlatAt Y g (b z.2) m (coeff R T) z := by
  obtain ⟨hr,ht,h⟩ := h
  have u : ∀ᶠ z in 𝓝 (0:D), ContinuousAt (coeff R T) z ∧
      (z.2 ≠ 0 → FlatAt Y g (b z.2) m (coeff R T) z) := by
    filter_upwards [(coeff_analytic hr ht).eventually_analyticAt,ht.eventually_analyticAt,
      h.eventually_nhds] with z ar at' hz
    refine ⟨ar.continuousAt,fun hn => ?_⟩
    have nn : ∀ᶠ v : D in 𝓝 z, v.2 ≠ 0 :=
      continuousAt_snd.eventually (eventually_ne_nhds hn)
    have ok := (hz.and nn).mono fun _ v => v.1 v.2
    obtain ⟨hol,_,ny,er,_,hs,eq⟩ := ok.self_of_nhds
    have base : ∀ᶠ v in 𝓝 z, v.2 = z.2 → Y.π.pt (g v) = b z.2 :=
      ok.mono fun _ v e => v.2.1.trans (congrArg b e)
    refine ⟨hol,base,fun x => ?_⟩
    have t : Tendsto (horizontalFlow z) (𝓝 0) (𝓝 z) := by
      simpa only [flat_origin] using (flat_analytic z).continuousAt.tendsto
    obtain ⟨p,e⟩ := flat_velocity (Y := Y) (y := y) (m := m) (r := r) (s := s) x hol
      ((t.eventually base).mono fun _ v => v rfl) hs eq at' (ok.mono fun _ v => v.2.2.2.2.1.symm)
    refine ⟨p,mul_left_cancel₀ ny ?_⟩
    exact e.trans (by rw [coeff,← mul_assoc,er])
  obtain ⟨ρ,hρ,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp u
  filter_upwards [(eventually_lt_nhds hρ).filter_mono nhdsWithin_le_nhds] with δ hd
  exact ⟨fun z hz => (sub (ball_subset_closedBall (ball_subset_ball hd.le hz))).1.continuousWithinAt,
    fun z hz => (sub (ball_subset_closedBall (ball_subset_ball hd.le hz))).2⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.ReadsFlat.uniform
