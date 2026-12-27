import JSP1045.PrymNodeOrdinary
import JSP1045.PrymNeckExact

/-! A horizontal derivative of the central primitive is computed by
evaluating the same ordinary differential in two presentations. -/
noncomputable section
set_option maxHeartbeats 290000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme Filter Topology
open OAI.NumberTheory.Transcendence LogFam LogSch Analytic Betti
open Neck
local notation "D" => ℂ × ℂ
variable {S : Scheme.{0}} {Y : SFT S} {b : S.pt ℂ} {G : D → Y.X.pt ℂ}
    {F r s : Y.X.Raw} {z : D}

theorem exact_velocity (x : Y.π.An b) (h : HolAt G z)
    (base : ∀ᶠ u in 𝓝 z, Y.π.pt (G u) = b)
    (hs : Y.X.RegAt (G z).support s) (hf : Y.X.RegAt (G z).support F)
    (e : ((od Y).stalk (G z).support).dx (F (G z).support) =
      r (G z).support • ((od Y).stalk (G z).support).dx (s (G z).support)) :
    HasDerivAt ((fun u => (G u).eval F) ∘ horizontalFlow z)
      ((G z).eval r * fderiv ℂ (fun u => (G u).eval s) z (1,0)) 0 := by
  let m : (omega Y).Raw := fun v => ((od Y).stalk v).dx (F v)
  have t : Tendsto (horizontalFlow z) (𝓝 0) (𝓝 z) := by
    simpa only [flat_origin] using (flat_analytic z).continuousAt.tendsto
  have fs : AnalyticAt ℂ (fun u => (G u).eval s) z := ((pt.regAt_eval hs).comp h).analyticAt
  have ff : AnalyticAt ℂ (fun u => (G u).eval F) z := ((pt.regAt_eval hf).comp h).analyticAt
  obtain ⟨_,one⟩ := flat_velocity (Y := Y) (y := 1) (m := m) (r := r) (s := s) x h
    (t.eventually base) hs (by rw [Pi.one_apply,one_smul];exact e) fs (.of_forall fun _ => rfl)
  obtain ⟨_,two⟩ := flat_velocity (Y := Y) (y := 1) (m := m) (r := 1) (s := F) x h
    (t.eventually base) hf rfl ff (.of_forall fun _ => rfl)
  have d := ff.differentiableAt.hasFDerivAt
  have dg : HasFDerivAt (fun u => (G u).eval F)
      (fderiv ℂ (fun u => (G u).eval F) z) (horizontalFlow z 0) := by
    rw [flat_origin]
    exact d
  rw [← one,two,map_one,one_mul]
  exact dg.comp_hasDerivAt 0 (flat_deriv z)

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.exact_velocity
