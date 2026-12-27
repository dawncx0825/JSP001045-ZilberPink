import JSP1045.PrymNeckNumerator
import JSP1045.PrymNodePieces
import JSP1045.PrymNodeIntegrate

/-! Fibral integrals attached to the two branches and the meridian.
The ambient map may also include the deck transformation. -/
noncomputable section
set_option maxHeartbeats 300000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme Filter Topology Metric
open OAI.NumberTheory.Transcendence LogFam LogSch Analytic Betti
open Neck Near.Vary
open scoped unitInterval
local notation "D" => ℂ × ℂ
local notation "𝓕" => 𝓝[>] (0:ℝ)
variable {S : Scheme.{0}} {Y : SFT S} {b : ℝ → S.pt ℂ} {X : Type}
    {g : D → Y.X.pt ℂ} {m : (omega Y).Raw} {R r : ℝ}
    {c : ∀ ε, (cochain ℂ (Y.π.An (b ε))).E 1}
    {j : ∀ ε, Y.π.An (b ε) → X} {F : D → X} {A : D → ℂ} {f : Strip X}

def OnDisk (Y : SFT S) (b : ℝ → S.pt ℂ) (j : ∀ ε, Y.π.An (b ε) → X)
    (c : ∀ ε, (cochain ℂ (Y.π.An (b ε))).E 1)
    (m : (omega Y).Raw) (g : D → Y.X.pt ℂ) (F : D → X) (R : ℝ) (τ : D → ℂ) :=
  ∀ᶠ ε in 𝓕, (cochain ℂ (Y.π.An (b ε))).Cycle (c ε) ∧
    ∀ z ∈ closedBall (0:D) R, τ z = (ε:ℂ)^2 → ∀ x : Y.π.An (b ε), j ε x = F z →
      x.val = g z ∧ LocalPrimitive Y (b ε) (c ε) m x

theorem OnDisk.half (a : OnDisk Y b j c m g F R Neck.time) (pr : Profile A R)
    (u : ∀ ε : ℝ, 0 < ε → Measures Y g (b ε) m A R ε)
    (hr : 0 < r) (sr : r ≤ R)
    (e : ∀ ε (i : I), f (ε,1) i = F (Neck.pt ε (Path.segment ε r i))) :
    Tracks (fun ε => Y.π.An (b ε)) j c f (fun ε => value (regular A) ε r) := by
  filter_upwards [a,self_mem_nhdsWithin,(eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds]
    with ε ha pos lt x y p hp
  have he : 0 < ε := pos
  have h (i : I) := (half_range he lt.le sr (segment_mem ε r i)).2
  have k (i : I) := ha.2 _ (h i).1 (h i).2 (p i) ((hp i).trans (e ε i))
  exact (u ε he).half pr ha.1 he lt.le sr p (fun i => (k i).1) (fun i => (k i).2)

theorem OnDisk.circle (a : OnDisk Y b j c m g F R Neck.time) (pr : Profile A R)
    (u : ∀ ε : ℝ, 0 < ε → Measures Y g (b ε) m A R ε) (hr : 0 < R)
    (e : ∀ ε (i : I), f (ε,1) i = F (mid ε (Path.segment 0 (2 * Real.pi) i))) :
    HasLimit (fun ε => Y.π.An (b ε)) j c f ((2 * Real.pi) • (A 0 * Complex.I)) := by
  refine ⟨angular (regular A) 0 (2 * Real.pi),by simpa using pr.circle 0 (2 * Real.pi),?_⟩
  filter_upwards [a,self_mem_nhdsWithin,(eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds]
    with ε ha pos lt x y p hp
  have he : 0 < ε := pos
  have h (i : I) := middle_range he lt.le (Path.segment 0 (2 * Real.pi) i)
  have k (i : I) := ha.2 _ (h i).1 (h i).2 (p i) ((hp i).trans (e ε i))
  exact (u ε he).circle pr ha.1 he lt.le _ _ p (fun i => (k i).1) (fun i => (k i).2)

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.OnDisk.half
#print axioms JSP1045.Prym.Graph.OnDisk.circle
