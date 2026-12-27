import JSP1045.PrymNodeExactVelocity
import JSP1045.PrymNodeExactBasis
import JSP1045.PrymNodeSpecialize
import JSP1045.PrymNeckShrink

/-! Evaluate the regular correction on a whole neighbourhood, including
the points outside the affine curve. In particular this works for
the deleted marked points of an exact graph column. -/
noncomputable section
set_option maxHeartbeats 310000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme Filter Topology Metric
open OAI.NumberTheory.Transcendence LogFam LogSch Analytic Betti
open Neck
local notation "D" => ℂ × ℂ
local notation "𝓕" => 𝓝[>] (0:ℝ)
variable {K : Type} [Field K] {P : SNC K} {G : D → P.bar.X.pt ℂ}
    {β : (Sp K).pt ℂ} {s a r F : P.bar.X.Raw}
local notation "E" => reading (P := P) G

theorem exact_disk (hg : HolAt G 0) (base : ∀ᶠ z in 𝓝 0, P.bar.π.pt (G z) = β)
    (hs : P.bar.X.RegAt (G 0).support s) (hr : P.bar.X.RegAt (G 0).support r)
    (hf : P.bar.X.RegAt (G 0).support F)
    (eq : ∀ᶠ x in 𝓝 (G 0).support,
      ((od P.bar).stalk x).dx (F x) = r x • ((od P.bar).stalk x).dx (s x)) :
    ∀ᶠ R in 𝓕, ∀ l m : ℂ, ‖l‖ < R → ‖m‖ < R →
      lineValue (coeff (E r) (E s)) l m 0 =
        E F (chord l m 0 1) - E F (chord l m 0 0) := by
  let x : P.bar.π.An β := ⟨G 0,base.self_of_nhds⟩
  have ak := reading_analytic (P := P) hg hs
  have rk := reading_analytic (P := P) hg hr
  have tg := (pt.continuous_support.tendsto _).comp hg.continuousAt.tendsto
  have good : ∀ᶠ z in 𝓝 (0:D), ContinuousAt (coeff (E r) (E s)) z ∧
      HasDerivAt (E F ∘ horizontalFlow z) (coeff (E r) (E s) z) 0 := by
    filter_upwards [hg.eventually,base.eventually_nhds,ak.eventually_analyticAt,
      rk.eventually_analyticAt,tg.eventually (hs.eventually.and (hf.eventually.and eq))]
      with z hz bz ass arr eh
    exact ⟨(coeff_analytic arr ass).continuousAt,
      exact_velocity (Y := P.bar) (r := r) x hz bz eh.1 eh.2.1 eh.2.2⟩
  filter_upwards [shrink_disk good] with R h l m hl hm
  exact exact_line (fun _ hz => (h _ hz).1.continuousWithinAt)
    (fun _ hz => (h _ hz).2) hl hm (by rw [norm_zero];exact (norm_nonneg _).trans_lt hl)

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.exact_disk
