import JSP1045.PrymLoopVary
import JSP1045.PrymLoopParts

/-! Strips varying along a compact homotopy of time axes. Only the new
axis is used for integrating forms, while the old one detects cycles. -/
noncomputable section
namespace JSP1045.Prym.Near.Vary
open Filter _root_.Topology Set unitInterval
open scoped unitInterval
variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B] {p : C(X,ℂ)} {d : C(X,X)}
  {base : X → B} {q : ℂ × I → B} {N : Set X}

structure LoopKit (p : C(X,ℂ)) (base : X → B) (q : ℂ × I → B) (d : C(X,X)) (N : Set X) where
  ordinary : ∀ x, StripChart p base q x → ℝ → Prop
  branch : ∀ x, BridgeChart p base q d x → ℝ → Prop
  smooth : ∀ x, p x = 0 → base x = q (0,0) → x ∉ N → ∃ T R, 0 < R ∧ ordinary x T R
  node : ∀ x, x ∈ N → ∃ T R, 0 < R ∧ branch x T R

abbrev Strip (X : Type) := (ℝ × I) → I → X

def splice (f g : Strip X) : Strip X := fun z t =>
  if h : (t : ℝ) ≤ 1 / 2 then f z ⟨2 * t, (mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, h⟩⟩
  else g z ⟨2 * t - 1, two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le, t.2.2⟩⟩

def backwards (f : Strip X) : Strip X := fun z t => f z (unitInterval.symm t)
def deckStrip (d : C(X,X)) (f : Strip X) : Strip X := fun z t => d (f z t)

def regularPart {x : X} (T : StripChart p base q x) (a b : ℝ × I → ℂ) : Strip X :=
  fun z s => T.lift z.2 ((1 - (s:ℝ) : ℂ) * a z + (s:ℝ) * b z, (z.1:ℂ)^2)

def halfPart {x : X} (T : BridgeChart p base q d x) (r : ℝ) : Strip X :=
  fun z s => T.lift z.2 (Neck.pt z.1 ((1 - (s:ℝ)) * z.1 + (s:ℝ) * r))

def circlePart {x : X} (T : BridgeChart p base q d x) : Strip X :=
  fun z s => T.lift z.2 (Neck.mid z.1 (2 * Real.pi * (s:ℝ)))

def Meets (f g : Strip X) : Prop :=
  ∀ᶠ ε in 𝓝[≥] (0:ℝ), ∀ h, f (ε,h) 1 = g (ε,h) 0

inductive StripPart (K : LoopKit p base q d N) (U : Set X) : Strip X → Prop
| regular {x T R} {a b : ℝ × I → ℂ} (h : K.ordinary x T R)
    (ha : ContinuousAt a (0,1)) (hb : ContinuousAt b (0,1))
    (ea : ‖a (0,1)‖ < R) (eb : ‖b (0,1)‖ < R)
    (inside : ∀ i, regularPart T a b (0,1) i ∈ U) : StripPart K U (regularPart T a b)
| half {x T R r} (h : K.branch x T R) (hr : 0 < r) (small : r < R)
    (inside : ∀ i, halfPart T r (0,1) i ∈ U) : StripPart K U (halfPart T r)
| circle {x T R} (h : K.branch x T R) (pos : 0 < R) (inside : x ∈ U) :
    StripPart K U (circlePart T)
| reverse {f} (hf : StripPart K U f) : StripPart K U (backwards f)
| deck {f} (hf : StripPart K U f) : StripPart K U (deckStrip d f)
| join {f g} (hf : StripPart K U f) (hg : StripPart K U g) (h : Meets f g) :
    StripPart K U (splice f g)

def Split (K : LoopKit p base q d N) (U V : Set X) (f : Strip X) : Prop :=
  StripPart K U f ∨ StripPart K V f ∨
    ∃ a b c, StripPart K U a ∧ StripPart K V b ∧ StripPart K U c ∧
      Meets a b ∧ Meets b c ∧ f = splice a (splice b c)

structure Loop (p : C(X,ℂ)) (base : X → B) (q : ℂ × I → B) where
  r : ℝ
  pos : 0 < r
  f : C((Ico 0 r × I) × I,X)
  edge : ∀ z, f (z,0) = f (z,1)
  time : ∀ z t, p (f (z,t)) = (z.1.val:ℂ)^2
  project : ∀ z t, base (f (z,t)) = q ((z.1.val:ℂ)^2,z.2)
  fixed : ∀ h t, f ((⟨0,le_rfl,pos⟩,h),t) = f ((⟨0,le_rfl,pos⟩,0),t)

def Loop.Adapted (L : Loop p base q) (K : LoopKit p base q d N) (U V : Set X) : Prop :=
  ∃ g, Split K U V g ∧ ∀ z t, L.f (z,t) = g (z.1.val,z.2) t

end JSP1045.Prym.Near.Vary
