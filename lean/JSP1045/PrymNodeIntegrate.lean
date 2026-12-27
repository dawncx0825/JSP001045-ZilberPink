import JSP1045.PrymNodePullGerm
import JSP1045.PrymNeckDomains

/-! Exact path evaluation at positive time on a radial half and on
a vanishing circle, using only cochain primitives on the smooth fibre. -/
noncomputable section
set_option maxHeartbeats 300000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme Filter Topology Function Metric Set
open OAI.NumberTheory.Transcendence LogFam LogSch Analytic Betti
open Neck
open scoped unitInterval
local notation "D" => ℂ × ℂ
variable {S : Scheme.{0}} {Y : SFT S} {b : S.pt ℂ}
    {g : D → Y.X.pt ℂ} {m : (omega Y).Raw} {R ε r : ℝ}
    {c : (cochain ℂ (Y.π.An b)).E 1} {x y : Y.π.An b} {A : D → ℂ}

def Measures (Y : SFT S) (g : D → Y.X.pt ℂ) (b : S.pt ℂ) (m : (omega Y).Raw)
    (A : D → ℂ) (R ε : ℝ) :=
  ∀ z ∈ closedBall (0 : D) R, z ∈ level ((ε:ℂ)^2) →
    Vertical Y g ((ε:ℂ)^2) b z ∧ measureFlow Y g ((ε:ℂ)^2) b m z = regular A z

theorem Measures.half (h : Measures Y g b m A R ε) (ha : Profile A R)
    (hc : (cochain ℂ (Y.π.An b)).Cycle c)
    (he : 0 < ε) (er : ε ≤ r) (hr : r ≤ R)
    (p : Path x y) (hp : ∀ i, (p i).val = g (Neck.pt ε (Path.segment ε r i)))
    (germ : ∀ i, LocalPrimitive Y b c m (p i)) :
    pathEval p c = value (regular A) ε r := by
  let L := (returnTo (Y := Y) x ∘ g) ∘ Neck.pt ε
  have eq (i) : L (Path.segment ε r i) = p i := by
    apply Subtype.ext
    rw [hp]
    exact returnTo_val (Y := Y) x (h _ (half_range he er hr (segment_mem ε r i)).2.1
      (half_range he er hr (segment_mem ε r i)).2.2).1.equal
  apply integrate_path hc L _ (radial (regular A) ε) _ (ha.half_integrable he er hr) p eq
  · intro u hu
    obtain ⟨pos,le,ev⟩ := half_range he er hr hu
    apply ContinuousAt.continuousWithinAt
    refine (h _ le ev).1.return_cont x (radial_speed ε u pos.ne').continuousAt rfl ?_
    filter_upwards [lt_mem_nhds pos] with v hv
    exact radial_time ε v (show 0 < v from hv).ne'
  · intro u hu
    obtain ⟨pos,le,ev⟩ := half_range he er hr hu
    apply (h _ le ev).1.half_change x pos _ (h _ le ev).2
    rw [← segment_eq_uIcc,← Path.range_segment] at hu
    obtain ⟨i,rfl⟩ := hu
    change LocalPrimitive Y b c m (L _)
    rw [eq]
    exact germ i

theorem Measures.circle (h : Measures Y g b m A R ε) (ha : Profile A R)
    (hc : (cochain ℂ (Y.π.An b)).Cycle c) (he : 0 < ε) (er : ε ≤ R)
    (a d : ℝ) (p : Path x y) (hp : ∀ i, (p i).val = g (mid ε (Path.segment a d i)))
    (germ : ∀ i, LocalPrimitive Y b c m (p i)) :
    pathEval p c = angular (regular A) a d ε := by
  let L := (returnTo (Y := Y) x ∘ g) ∘ mid ε
  have eq (i) : L (Path.segment a d i) = p i := by
    apply Subtype.ext
    rw [hp]
    exact returnTo_val (Y := Y) x (h _ (middle_range he er _).1 (middle_range he er _).2).1.equal
  apply integrate_path hc L _ (fun u => regular A (mid ε u) * Complex.I) _
    (ha.middle_integrable he er a d) p eq
  · intro u _
    have w := middle_range he er u
    exact ((h _ w.1 w.2).1.return_cont x (circle_speed ε u).continuousAt rfl
      (.of_forall fun v => mid_time ε v)).continuousWithinAt
  · intro u hu
    have w := middle_range he er u
    apply (h _ w.1 w.2).1.circle_change x _ (h _ w.1 w.2).2
    rw [← segment_eq_uIcc,← Path.range_segment] at hu
    obtain ⟨i,rfl⟩ := hu
    change LocalPrimitive Y b c m (L _)
    rw [eq]
    exact germ i

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.Measures.half
#print axioms JSP1045.Prym.Graph.Measures.circle
