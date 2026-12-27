import JSP1045.PrymNodePullGerm
import JSP1045.PrymNeckChord

/-! On a smooth chart the quotient of the regular numerator by the
root can be integrated on ordinary straight segments. -/
noncomputable section
set_option maxHeartbeats 285000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme Filter Topology
open OAI.NumberTheory.Transcendence LogFam LogSch Analytic Betti
open Neck
local notation "D" => ℂ × ℂ

lemma flat_origin (z : D) : horizontalFlow z 0 = z := Prod.ext (add_zero _) rfl

lemma flat_deriv (z : D) : HasDerivAt (horizontalFlow z) ((1,0) : D) 0 :=
  ((hasDerivAt_id' (0:ℂ)).const_add z.1).prodMk (hasDerivAt_const _ z.2)

lemma flat_analytic (z : D) : AnalyticAt ℂ (horizontalFlow z) 0 :=
  (analyticAt_const.add analyticAt_id).prod analyticAt_const

variable {S : Scheme.{0}} {Y : SFT S} {b : S.pt ℂ} {g : D → Y.X.pt ℂ}
    {m : (omega Y).Raw} {c : (cochain ℂ (Y.π.An b)).E 1} (x : Y.π.An b)

theorem flat_velocity {z : D} {y r s : Y.X.Raw}
    (h : HolAt g z) (proj : ∀ᶠ t in 𝓝 0, Y.π.pt (g (horizontalFlow z t)) = b)
    (hs : Y.X.RegAt (g z).support s)
    (eq : y (g z).support • m (g z).support =
      r (g z).support • ((od Y).stalk (g z).support).dx (s (g z).support))
    {T : D → ℂ} (ht : AnalyticAt ℂ T z)
    (e : ∀ᶠ u in 𝓝 z, (g u).eval s = T u) :
    let p := (returnTo (Y := Y) x ∘ g) ∘ horizontalFlow z
    HolAt p 0 ∧
    (g z).eval y * analyticValue (X := Y) (holVelocity p 0) m =
      (g z).eval r * fderiv ℂ T z (1,0) := by
  let p := (returnTo (Y := Y) x ∘ g) ∘ horizontalFlow z
  have ep : (fun w => (p w).val) =ᶠ[𝓝 0] g ∘ horizontalFlow z :=
    proj.mono fun _ h' => returnTo_val (Y := Y) x h'
  have orig : (p 0).val = g z := ep.self_of_nhds.trans (congrArg g (flat_origin z))
  have hf := flat_analytic z
  have hp : HolAt p 0 := by
    apply regAt_subtype.mpr
    exact ((show HolAt g (horizontalFlow z 0) by rw [flat_origin];exact h).comp
      (holAt_of_analyticAt hf)).congr ep.symm
  have E := root_velocity (Y := Y) (y := y) (m := m) (r := r) (s := s)
    hp (by rw [orig];exact hs) (by rw [orig];exact eq)
  have t : Tendsto (horizontalFlow z) (𝓝 0) (𝓝 z) := by
    simpa only [flat_origin] using hf.continuousAt.tendsto
  have er : (fun w => (p w).val.eval s) =ᶠ[𝓝 0] T ∘ horizontalFlow z := by
    filter_upwards [ep,t.eventually e] with w hw he
    rw [hw]
    exact he
  have d : HasFDerivAt T (fderiv ℂ T z) (horizontalFlow z 0) := by
    rw [flat_origin]
    exact ht.differentiableAt.hasFDerivAt
  rw [er.deriv_eq,(d.comp_hasDerivAt 0 (flat_deriv z)).deriv] at E
  exact ⟨hp,(congrArg (· * _) (congrArg (fun u => u.eval y) orig.symm)).trans
    (E.trans (congrArg (· * _) (congrArg (fun u => u.eval r) orig)))⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.flat_velocity
