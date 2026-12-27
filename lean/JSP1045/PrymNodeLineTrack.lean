import JSP1045.PrymNeckLastChord
import JSP1045.PrymNodeRingTrack
import JSP1045.PrymNodeFlatRead

/-! The limiting chord is obtained by evaluating the very same
analytic coefficient at time zero. -/
noncomputable section
set_option maxHeartbeats 340000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme Filter Topology Metric
open OAI.NumberTheory.Transcendence LogFam LogSch Analytic Betti
open Neck Near.Vary
open scoped unitInterval
local notation "D" => ℂ × ℂ
local notation "𝓕" => 𝓝[>] (0:ℝ)
variable {S : Scheme.{0}} {Y : SFT S} {b : ℝ → S.pt ℂ} {X : Type}
    {g : D → Y.X.pt ℂ} {m : (omega Y).Raw} {R : ℝ}
    {c : ∀ ε, (cochain ℂ (Y.π.An (b ε))).E 1}
    {j : ∀ ε, Y.π.An (b ε) → X} {F : D → X} {w : D → ℂ} {f : Strip X}
    {u v : ℝ × I → ℂ}

attribute [local irreducible] lineValue
theorem OnDisk.line (a : OnDisk Y b j c m g F R Prod.snd) (hw : ContinuousOn w (ball 0 R))
    (h : ∀ᶠ ε : ℝ in 𝓕, ∀ z ∈ ball (0:D) R, z.2 = (ε:ℂ)^2 → FlatAt Y g (b ε) m w z)
    (hu : ContinuousAt u (0,1)) (hv : ContinuousAt v (0,1))
    (eu : ‖u (0,1)‖ < R) (ev : ‖v (0,1)‖ < R)
    (e : ∀ ε (i : I), f (ε,1) i = F (chord (u (ε,1)) (v (ε,1)) ((ε:ℂ)^2) i)) :
    HasLimit (fun ε => Y.π.An (b ε)) j c f (lineValue w (u (0,1)) (v (0,1)) 0) := by
  obtain ⟨lim,near⟩ := last_chord hw hu hv eu ev
  refine ⟨_,lim,?_⟩
  filter_upwards [a,h,near] with ε ha he good x y p hp
  obtain ⟨lu,lv,lt⟩ := good
  have k (i : I) := ha.2 _ (ball_subset_closedBall (chord_in lu lv lt i.prop)) rfl (p i)
    ((hp i).trans (e ε i))
  exact FlatAt.integrate hw lu lv lt he ha.1 p (fun i => (k i).1) (fun i => (k i).2)

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.OnDisk.line
