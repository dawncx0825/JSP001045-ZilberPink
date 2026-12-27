import JSP1045.PrymNodeBoth
import JSP1045.PrymNodePieceOps

/-! A single kit suffices for any finite family of cochains, forms
and windows. The radius is chosen after the centre and before any
individual arc in a subdivision. -/
noncomputable section
set_option maxHeartbeats 240000
namespace JSP1045.Prym.Near.Vary
open Filter _root_.Topology Set
open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval
variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    {p : C(X,ℂ)} {d : C(X,X)} {base : X → B} {q : ℂ × I → B} {N : Set X}

structure PathTest (X : Type) where
  window : Set X
  check : Strip X → Prop
  reverse : ∀ {f}, check f → check (backwards f)
  join : ∀ {f g}, check f → check g → Meets f g → check (splice f g)

def PathTest.ordinary (a : PathTest X) (d : C(X,X)) {x : X} (T : StripChart p base q x)
    (R : ℝ) : Prop :=
  x ∈ a.window → ∀ l w : ℝ × I → ℂ, ContinuousAt l (0,1) → ContinuousAt w (0,1) →
    ‖l (0,1)‖ < R → ‖w (0,1)‖ < R → Both d a.check (regularPart T l w)

def PathTest.branch (a : PathTest X) {x : X} (T : BridgeChart p base q d x)
    (R : ℝ) : Prop :=
  x ∈ a.window → (∀ r : ℝ, 0 < r → r < R → Both d a.check (halfPart T r)) ∧
    (0 < R → Both d a.check (circlePart T))

def PathTest.passes (a : PathTest X) (K : LoopKit p base q d N) :=
  ∀ f, ChartPart K a.window f → a.check f

theorem PathTest.pass (a : PathTest X) (K : LoopKit p base q d N)
    (inv : Function.Involutive d)
    (o : ∀ x T R, K.ordinary x T R → a.ordinary d T R)
    (b : ∀ x T R, K.branch x T R → a.branch T R) : a.passes K := by
  intro f h
  exact (h.both inv a.check a.reverse a.join
    (fun {x T R l w} ht hx => o x T R ht hx l w)
    (fun {x T R r} ht hx => (b x T R ht hx).1 r)
    (fun {x T R} ht hx => (b x T R ht hx).2)).1

def slowTest {Z : ℝ → Type} [∀ ε, TopologicalSpace (Z ε)]
    (j : ∀ ε, Z ε → X) (c : ∀ ε, (cochain ℂ (Z ε)).E 1)
    (hc : ∀ᶠ ε in 𝓝[>] (0:ℝ), (cochain ℂ (Z ε)).Cycle (c ε))
    (U : Set X) : PathTest X where
  window := U
  check := HasSlow Z j c
  reverse h := h.reverse hc
  join h k e := h.join hc k e

end JSP1045.Prym.Near.Vary
#print axioms JSP1045.Prym.Near.Vary.PathTest.pass
