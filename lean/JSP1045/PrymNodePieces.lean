import JSP1045.PrymLoopVaryParts
import JSP1045.PrymNeckGrowth
import OAI.NumberTheory.Transcendence.Geo.Betti.Path

/-! Track the integral of a strip on a family of fibres with a
projection to one fixed ambient space. This formulation also applies
when the lift is defined only for small positive parameters. -/
noncomputable section
namespace JSP1045.Prym.Near.Vary
open Filter _root_.Topology
open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval
variable {X : Type} (Z : ℝ → Type) [∀ ε, TopologicalSpace (Z ε)]
    (j : ∀ ε, Z ε → X) (c : ∀ ε, (cochain ℂ (Z ε)).E 1) (f : Strip X)
local notation "𝓕" => 𝓝[>] (0:ℝ)

def Tracks (v : ℝ → ℂ) : Prop :=
  ∀ᶠ ε in 𝓕, ∀ {x y : Z ε} (p : Path x y),
    (∀ i, j ε (p i) = f (ε,1) i) → pathEval p (c ε) = v ε

def HasSlow : Prop := ∃ v : ℝ → ℂ, Neck.Slow v ∧ Tracks Z j c f v

def HasLimit (w : ℂ) : Prop :=
  ∃ v : ℝ → ℂ, Tendsto v 𝓕 (𝓝 w) ∧ Tracks Z j c f v

variable {Z j c f} {w : ℂ} {v : ℝ → ℂ}

theorem HasLimit.slow (h : HasLimit Z j c f w) : HasSlow Z j c f := by
  obtain ⟨u,e,k⟩ := h
  exact ⟨u,.of_limit e,k⟩

theorem Tracks.reverse (h : Tracks Z j c f v)
    (hc : ∀ᶠ ε in 𝓕, (cochain ℂ (Z ε)).Cycle (c ε)) :
    Tracks Z j c (backwards f) (fun ε => -v ε) := by
  filter_upwards [h,hc] with ε he cy x y p hp
  have d := he p.symm (fun i => by
    change j ε (p (unitInterval.symm i)) = _
    rw [hp]
    simp [backwards])
  rw [pathEval_symm cy] at d
  exact (neg_eq_iff_eq_neg.mp d)

end JSP1045.Prym.Near.Vary
#print axioms JSP1045.Prym.Near.Vary.Tracks.reverse
