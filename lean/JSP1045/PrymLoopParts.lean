import JSP1045.PrymLoopCharts
import JSP1045.PrymNeckCircle

/-! A finite vocabulary for the strips in a lifted closed path. The
predicates let the user require analytic or algebro-geometric properties
of each selected local coordinate. -/
noncomputable section
namespace JSP1045.Prym.Near
open Filter _root_.Topology Set unitInterval
open scoped unitInterval

variable {X : Type} [TopologicalSpace X] {p : C(X,ℂ)} {d : C(X,X)} {N : Set X}

structure LoopKit (p : C(X,ℂ)) (d : C(X,X)) (N : Set X) where
  ordinary : ∀ x, StripChart p x → ℝ → Prop
  branch : ∀ x, BridgeChart p d x → ℝ → Prop
  smooth : ∀ x, p x = 0 → x ∉ N → ∃ T R, 0 < R ∧ ordinary x T R
  node : ∀ x, x ∈ N → ∃ T R, 0 < R ∧ branch x T R

abbrev Strip (X : Type) := ℝ → I → X

def splice (f g : Strip X) : Strip X := fun ε t =>
  if h : (t : ℝ) ≤ 1 / 2 then f ε ⟨2 * t, (mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, h⟩⟩
  else g ε ⟨2 * t - 1, two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le, t.2.2⟩⟩

def backwards (f : Strip X) : Strip X := fun ε t => f ε (unitInterval.symm t)
def deckStrip (d : C(X,X)) (f : Strip X) : Strip X := fun ε t => d (f ε t)

def regularPart {x : X} (T : StripChart p x) (a b : ℝ → ℂ) : Strip X :=
  fun ε s => T.lift ((1 - (s:ℝ) : ℂ) * a ε + (s:ℝ) * b ε, (ε:ℂ)^2)

def halfPart {x : X} (T : BridgeChart p d x) (r : ℝ) : Strip X :=
  fun ε s => T.lift (Neck.pt ε ((1 - (s:ℝ)) * ε + (s:ℝ) * r))

def circlePart {x : X} (T : BridgeChart p d x) : Strip X :=
  fun ε s => T.lift (Neck.mid ε (2 * Real.pi * (s:ℝ)))

inductive StripPart (K : LoopKit p d N) (U : Set X) : Strip X → Prop
| regular {x T R} {a b : ℝ → ℂ} (h : K.ordinary x T R)
    (ha : ContinuousAt a 0) (hb : ContinuousAt b 0)
    (ea : ‖a 0‖ < R) (eb : ‖b 0‖ < R) (inside : ∀ i, regularPart T a b 0 i ∈ U) :
    StripPart K U (regularPart T a b)
| half {x T R r} (h : K.branch x T R) (hr : 0 < r) (small : r < R)
    (inside : ∀ i, halfPart T r 0 i ∈ U) : StripPart K U (halfPart T r)
| circle {x T R} (h : K.branch x T R) (pos : 0 < R) (inside : x ∈ U) :
    StripPart K U (circlePart T)
| reverse {f} (hf : StripPart K U f) : StripPart K U (backwards f)
| deck {f} (hf : StripPart K U f) : StripPart K U (deckStrip d f)
| join {f g : Strip X} (hf : StripPart K U f) (hg : StripPart K U g)
    (h : ∀ᶠ ε in 𝓝[≥] (0:ℝ), f ε 1 = g ε 0) : StripPart K U (splice f g)
| germ {f g : Strip X} (hf : StripPart K U f)
    (h : ∀ᶠ ε in 𝓝[≥] (0:ℝ), f ε = g ε) : StripPart K U g

end JSP1045.Prym.Near
