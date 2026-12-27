import JSP1045.PrymLoopKit

/-! Propagate a pair of estimates simultaneously. The deck transformation
can appear inside a concatenation, including for paths with moving ends. -/
noncomputable section
namespace JSP1045.Prym.Near.Vary
open Filter _root_.Topology Set
open scoped unitInterval
variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    {p : C(X,ℂ)} {d : C(X,X)} {base : X → B} {q : ℂ × I → B} {N : Set X}
    {K : LoopKit p base q d N} {U : Set X} {f g : Strip X}

lemma deck_meets (d : C(X,X)) (e : Meets f g) : Meets (deckStrip d f) (deckStrip d g) :=
  Filter.Eventually.mono e fun _ h i => congrArg d (h i)

lemma deck_splice (d : C(X,X)) (f g : Strip X) :
    deckStrip d (splice f g) = splice (deckStrip d f) (deckStrip d g) := by
  funext z t
  unfold deckStrip splice
  split <;> rfl

def Both (d : C(X,X)) (P : Strip X → Prop) (f : Strip X) := P f ∧ P (deckStrip d f)

theorem ChartPart.both (hf : ChartPart K U f) (inv : Function.Involutive d)
    (P : Strip X → Prop)
    (rev : ∀ {f}, P f → P (backwards f))
    (add : ∀ {f g}, P f → P g → Meets f g → P (splice f g))
    (ord : ∀ {x T R} {a b : ℝ × I → ℂ}, K.ordinary x T R → x ∈ U →
      ContinuousAt a (0,1) → ContinuousAt b (0,1) →
      ‖a (0,1)‖ < R → ‖b (0,1)‖ < R → Both d P (regularPart T a b))
    (half : ∀ {x T R r}, K.branch x T R → x ∈ U → 0 < r → r < R →
      Both d P (halfPart T r))
    (ring : ∀ {x T R}, K.branch x T R → x ∈ U → 0 < R → Both d P (circlePart T)) :
    Both d P f := by
  induction hf with
  | regular h hx ha hb ea eb _ => exact ord h hx ha hb ea eb
  | @half x T R r h hr sr inside =>
    have hh := inside 0
    have eq : halfPart T r (0,1) 0 = x := by
      simp only [halfPart,Neck.pt]
      convert T.center 1 using 2 <;> ext <;> simp
    exact half h (eq ▸ hh) hr sr
  | circle h pos hx => exact ring h hx pos
  | reverse _ ih => exact ⟨rev ih.1,rev ih.2⟩
  | @deck f _ ih =>
    have e : deckStrip d (deckStrip d f) = f := funext fun z => funext fun i => inv _
    exact ⟨ih.2,e.symm ▸ ih.1⟩
  | join _ _ meet h k =>
    refine ⟨add h.1 k.1 meet,?_⟩
    rw [deck_splice]
    exact add h.2 k.2 (deck_meets d meet)

end JSP1045.Prym.Near.Vary
#print axioms JSP1045.Prym.Near.Vary.ChartPart.both
