import JSP1045.PrymNodeCriterion
import JSP1045.PrymDivSeen

/-! The common kit supplies the trace on the central fibre,
including the chosen representative rather than just its class. -/
noncomputable section
namespace JSP1045.Prym.Near.Vary
open Filter _root_.Topology
open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval
variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {Z : ℝ → Type} [∀ ε, TopologicalSpace (Z ε)]
    (j : ∀ ε, Z ε → X) (c : ∀ ε, (cochain ℂ (Z ε)).E 1)
    (i : Y → X) (a : (cochain ℂ Y).E 1)
    (hc : ∀ᶠ ε in 𝓝[>] (0:ℝ), (cochain ℂ (Z ε)).Cycle (c ε))
    (ha : (cochain ℂ Y).Cycle a) (U : Set X)

def seenTest : PathTest X where
  window := U
  check := Seen j c i a
  reverse h := h.reverse hc ha
  join h k e := h.join k hc ha e

variable [TopologicalSpace B]
    {p : C(X,ℂ)} {d : C(X,X)} {base : X → B} {q : ℂ × I → B} {N : Set X}

lemma seenTest_iff (K : LoopKit p base q d N) :
    (seenTest j c i a hc ha U).passes K ↔ CentralTrace j c K U i a := Iff.rfl

end JSP1045.Prym.Near.Vary
#print axioms JSP1045.Prym.Near.Vary.seenTest_iff
