import JSP1045.PrymLoopNeck
import JSP1045.PrymNodePathCharts
import JSP1045.PrymNearBoundary

/-! The shrinking argument for integration needs the ordinary chart
center to lie in the chosen patch. This holds by construction of all
regular segments in that patch. -/
noncomputable section
namespace JSP1045.Prym.Near.Vary
open Filter _root_.Topology Set unitInterval Neck
open scoped unitInterval
variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B] {p : C(X,ℂ)} {d : C(X,X)}
  {base : X → B} {q : ℂ × I → B} {N : Set X}

inductive ChartPart (K : LoopKit p base q d N) (U : Set X) : Strip X → Prop
| regular {x T R} {a b : ℝ × I → ℂ} (h : K.ordinary x T R) (hx : x ∈ U)
    (ha : ContinuousAt a (0,1)) (hb : ContinuousAt b (0,1))
    (ea : ‖a (0,1)‖ < R) (eb : ‖b (0,1)‖ < R)
    (inside : ∀ i, regularPart T a b (0,1) i ∈ U) : ChartPart K U (regularPart T a b)
| half {x T R r} (h : K.branch x T R) (hr : 0 < r) (small : r < R)
    (inside : ∀ i, halfPart T r (0,1) i ∈ U) : ChartPart K U (halfPart T r)
| circle {x T R} (h : K.branch x T R) (pos : 0 < R) (inside : x ∈ U) :
    ChartPart K U (circlePart T)
| reverse {f} (hf : ChartPart K U f) : ChartPart K U (backwards f)
| deck {f} (hf : ChartPart K U f) : ChartPart K U (deckStrip d f)
| join {f g} (hf : ChartPart K U f) (hg : ChartPart K U g) (h : Meets f g) :
    ChartPart K U (splice f g)

def ChartSplit (K : LoopKit p base q d N) (U V : Set X) (f : Strip X) : Prop :=
  ChartPart K U f ∨ ChartPart K V f ∨
    ∃ a b c, ChartPart K U a ∧ ChartPart K V b ∧ ChartPart K U c ∧
      Meets a b ∧ Meets b c ∧ f = splice a (splice b c)

def Loop.Located (L : Loop p base q) (K : LoopKit p base q d N) (U V : Set X) : Prop :=
  ∃ g, ChartSplit K U V g ∧ ∀ z t, L.f (z,t) = g (z.1.val,z.2) t

variable {x : X} {U V : Set X} {K : LoopKit p base q d N}

theorem circle_located (hq : ∀ i, q (0,i) = q (0,0)) (o : IsOpen U) (u : x ∈ U)
    {T : BridgeChart p base q d x} {H : ℝ} (k : K.branch x T H) (h : 0 < H) :
    ∃ L : Loop p base q, L.Located K U V ∧
      ∀ z t, L.f (z,t) = T.lift z.2 (mid z.1.val (2 * Real.pi * (t:ℝ))) := by
  obtain ⟨L,_,e⟩ := circle_lift (V := V) hq o u k h
  exact ⟨L,⟨_,Or.inl (.circle k h u),e⟩,e⟩

end JSP1045.Prym.Near.Vary
#print axioms JSP1045.Prym.Near.Vary.circle_located

namespace JSP1045.Prym.WholeCover
open AlgebraicGeometry CategoryTheory Scheme Function Set
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Analytic
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Near Filter _root_.Topology
open scoped unitInterval

variable {K J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}
    (F : WholeCover W u C) (q : ℂ × I → (Sp C.Y.A).pt ℂ)

def centralNodesSet : Set (F.curve.X.pt ℂ) :=
  {x | F.curve.π.pt x = q (0,0) ∧ F.nodalPoint x}

lemma in_center {x : F.curve.X.pt ℂ}
    (hz : F.totalTime x = 0) (hs : F.curve.π.pt x = q (0,0)) :
    x ∈ F.centralNodesSet q ↔ F.totalFlip x = x :=
  ⟨fun m => F.fixed_node hz m.2,fun m => ⟨hs,F.node_fixed hz m⟩⟩

lemma same_base (x : F.curve.X.pt ℂ) :
    F.curve.π.pt (F.totalFlip x) = F.curve.π.pt x := by
  change F.curve.π.pt (F.flip.hom.pt x) = _
  rw [← pt.pt_comp,F.flip.over]

variable {q} (O : ∀ x, Vary.StripChart F.totalTime F.curve.π.pt q x → ℝ → Prop)
    (B : ∀ x, Vary.BridgeChart F.totalTime F.curve.π.pt q F.totalFlip x → ℝ → Prop)
    {y : (Sp C.Y.A).pt ℂ} (a : Vary.Motion (Near.time C) q y)

include a in
lemma zero_on_nodes {x : F.curve.X.pt ℂ} (hx : x ∈ F.centralNodesSet q) :
    F.totalTime x = 0 := by
  change Near.time C (F.curve.π.pt x) = _
  rw [hx.1]
  exact (a.time 0).self_of_nhds

def loopKit [Smooth X.π] (hd : ∀ x, X.π.rdim x = 1)
    (a : Vary.Motion (Near.time C) q y)
    (ord : ∀ x, F.totalTime x = 0 → F.curve.π.pt x = q (0,0) → ¬ F.nodalPoint x →
      ∀ T : Vary.StripChart F.totalTime F.curve.π.pt q x,
      HolAt (T.lift 1) 0 → ∀ᶠ R in 𝓝[>] (0:ℝ), O x T R)
    (br : ∀ x ∈ F.centralNodesSet q, ∀ T : Vary.BridgeChart F.totalTime F.curve.π.pt q F.totalFlip x,
      F.PathRoot T → ∀ᶠ R in 𝓝[>] (0:ℝ), B x T R) :
    Vary.LoopKit F.totalTime F.curve.π.pt q F.totalFlip (F.centralNodesSet q) where
  ordinary := O
  branch := B
  smooth := by
    intro x hz e n
    have ns : ¬ F.nodalPoint x := fun h => n ⟨e,h⟩
    have m : Vary.Motion (Near.time C) q (F.curve.π.pt x) := by rw [e,a.center]; exact a
    obtain ⟨T,t⟩ := F.path_strip hd m hz ns
    exact ⟨T, (eventually_mem_nhdsWithin.and (ord x hz e ns T t)).exists⟩
  node := by
    intro x n
    have m : Vary.Motion (Near.time C) q (F.curve.π.pt x) := by rw [n.1,a.center]; exact a
    obtain ⟨T,t⟩ := F.path_bridge hd m (F.zero_on_nodes a n) n.2
    exact ⟨T, (eventually_mem_nhdsWithin.and (br x n T t)).exists⟩

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.loopKit
