import JSP1045.PrymDivGluePeriod
import JSP1045.PrymNodePieceOps
import JSP1045.PrymNodeBoth

/-! Reduce convergence to ordinary straight segments, radial segments
and vanishing circles, retaining the central arc in its own window. -/
noncomputable section
set_option maxHeartbeats 170000
namespace JSP1045.Prym.Near.Vary
open Filter _root_.Topology Set
open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval
local notation "𝓕" => 𝓝[>] (0:ℝ)


variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B] {p : C(X,ℂ)} {d : C(X,X)}
    {base : X → B} {q : ℂ × I → B} {N : Set X}
    {K : LoopKit p base q d N} {U V : Set X} {L : Loop p base q}
    {Z : ℝ → Type} [∀ ε, TopologicalSpace (Z ε)]
    {j : ∀ ε, Z ε → X} {c b : ∀ ε, (cochain ℂ (Z ε)).E 1}
    {u v w f : Strip X} {A B₀ C₀ D : ℝ → ℂ}

variable {Y : Type} [TopologicalSpace Y] {h : ℝ → ℂ} {z : ∀ ε, cohom ℂ (Z ε) 1}
    {i : Y → X} {a r : (cochain ℂ Y).E 1} {g : X → ℂ}


def Seen (j : ∀ ε, Z ε → X) (c : ∀ ε, (cochain ℂ (Z ε)).E 1)
    (i : Y → X) (a : (cochain ℂ Y).E 1) (f : Strip X) : Prop :=
  ∀ {x y : Y} (γ : Path x y), (∀ t, i (γ t) = f (0,1) t) →
    HasLimit Z j c f (pathEval γ a)

lemma Seen.reverse (h : Seen j c i a f)
    (hc : ∀ᶠ ε in 𝓕, (cochain ℂ (Z ε)).Cycle (c ε)) (ha : (cochain ℂ Y).Cycle a) :
    Seen j c i a (backwards f) := by
  intro x y γ e
  have k := h γ.symm fun t => by
    change i (γ (unitInterval.symm t)) = _
    rw [e]
    simp [backwards]
  rw [pathEval_symm ha] at k
  simpa only [neg_neg] using k.reverse hc

lemma Seen.join (l : Seen j c i a u) (r : Seen j c i a v)
    (hc : ∀ᶠ ε in 𝓕, (cochain ℂ (Z ε)).Cycle (c ε)) (ha : (cochain ℂ Y).Cycle a)
    (meet : Meets u v) : Seen j c i a (splice u v) := by
  intro x y γ e
  obtain ⟨p,α,β,rfl,jα,jβ⟩ := split_path (j := i) γ meet.at_zero e
  rw [pathEval_trans ha]
  exact (l α jα).join hc (r β jβ) meet

theorem CentralTrace.of_pieces
    (hc : ∀ᶠ ε in 𝓕, (cochain ℂ (Z ε)).Cycle (c ε)) (ha : (cochain ℂ Y).Cycle a)
    (inv : Function.Involutive d)
    (ord : ∀ {x T R} {α β : ℝ × I → ℂ}, K.ordinary x T R → x ∈ U →
      ContinuousAt α (0,1) → ContinuousAt β (0,1) → ‖α (0,1)‖ < R → ‖β (0,1)‖ < R →
      (∀ t, regularPart T α β (0,1) t ∈ U) → Both d (Seen j c i a) (regularPart T α β))
    (half : ∀ {x T R r}, K.branch x T R → x ∈ U → 0 < r → r < R →
      (∀ t, halfPart T r (0,1) t ∈ U) → Both d (Seen j c i a) (halfPart T r))
    (ring : ∀ {x T R}, K.branch x T R → x ∈ U → 0 < R →
      Both d (Seen j c i a) (circlePart T)) :
    CentralTrace j c K U i a := by
  intro f hf
  suffices Both d (Seen j c i a) f from @this.1
  induction hf with
  | regular h hx hα hβ eα eβ inside => exact ord h hx hα hβ eα eβ inside
  | @half x T R r h hr sr inside =>
    have hh := inside 0
    have eq : halfPart T r (0,1) 0 = x := by
      have j0 : T.lift 1 (0,0) = x := T.center 1
      simpa [halfPart,Neck.pt] using j0
    exact half h (eq ▸ hh) hr sr inside
  | circle h pos hx => exact ring h hx pos
  | reverse _ ih => exact ⟨Seen.reverse (@ih.1) hc ha,Seen.reverse (@ih.2) hc ha⟩
  | @deck f _ ih =>
    have e : deckStrip d (deckStrip d f) = f := funext fun z => funext fun t => inv _
    exact ⟨@ih.2, by rw [e]; exact @ih.1⟩
  | join _ _ meet h k =>
    refine ⟨Seen.join (@h.1) (@k.1) hc ha meet,?_⟩
    rw [deck_splice]
    exact Seen.join (@h.2) (@k.2) hc ha (deck_meets d meet)

end JSP1045.Prym.Near.Vary
#print axioms JSP1045.Prym.Near.Vary.CentralTrace.of_pieces
end

/-! Recognize the value on an ordinary or radial segment on one
sheet of a nodal fibre, including when one endpoint is a node. -/
noncomputable section
namespace JSP1045.Prym.Near.Vary
open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

variable {X Y W A : Type} [TopologicalSpace Y] [TopologicalSpace W]
    {Z : ℝ → Type} [∀ ε, TopologicalSpace (Z ε)] {j : ∀ ε, Z ε → X}
    {c : ∀ ε, (cochain ℂ (Z ε)).E 1} {i : Y → X} {a : (cochain ℂ Y).E 1}
    {f : Strip X} {v : ℂ}
    {O : X → A} {J : W → A} {y s : X → ℂ} {r l : C(W,Y)}

structure SheetMap (i : Y → X) (O : X → A) (J : W → A)
    (y s : X → ℂ) (r l : C(W,Y)) : Prop where
  pos : ∀ z x, O (i z) = J x → y (i z) = s (i z) → z = r x
  neg : ∀ z x, O (i z) = J x → y (i z) = -s (i z) → z = l x

lemma SheetMap.comp {U : Type} [TopologicalSpace U] (e : SheetMap i O J y s r l)
    (g : C(U,W)) :
    SheetMap i O (J ∘ g) y s (r.comp g) (l.comp g) :=
  ⟨fun z x => e.pos z (g x),fun z x => e.neg z (g x)⟩

lemma SheetMap.restrict {U D : Type} [TopologicalSpace U] [TopologicalSpace D]
    (e : SheetMap i O J y s r l) (g : C(U,W)) (b : D → Y)
    (inj : Function.Injective b) (r' l' : C(U,D))
    (hr : ∀ x, b (r' x) = r (g x)) (hl : ∀ x, b (l' x) = l (g x)) :
    SheetMap (i ∘ b) O (J ∘ g) y s r' l' :=
  ⟨fun z x h m => inj ((e.pos _ _ h m).trans (hr x).symm),
    fun z x h m => inj ((e.neg _ _ h m).trans (hl x).symm)⟩

def Signed (j : ∀ ε, Z ε → X) (c : ∀ ε, (cochain ℂ (Z ε)).E 1)
    (f : Strip X) (y s : X → ℂ) (v : ℂ) : Prop :=
  ∃ u : ℂ, (u = 1 ∨ u = -1) ∧
    (∀ t, y (f (0,1) t) * u = s (f (0,1) t)) ∧ HasLimit Z j c f (u * v)

theorem Seen.of_sheet (e : SheetMap i O J y s r l)
    (lim : Signed j c f y s v) {x₀ x₁ : W} (γ : Path x₀ x₁)
    (proj : ∀ t, J (γ t) = O (f (0,1) t))
    (read : pathEval (γ.map r.continuous) a = v ∧ pathEval (γ.map l.continuous) a = -v) :
    Seen j c i a f := by
  intro z w β h
  have eq (t) : O (i (β t)) = J (γ t) := (congrArg O (h t)).trans (proj t).symm
  obtain ⟨u,hu,m,hv⟩ := lim
  rcases hu with rfl|rfl
  · have p (t) : β t = γ.map r.continuous t := by
      apply e.pos _ _ (eq t)
      rw [h]
      simpa using m t
    rw [pathEval_congr p,read.1]
    rwa [one_mul] at hv
  have p (t) : β t = γ.map l.continuous t := by
    apply e.neg _ _ (eq t)
    rw [h,← m t]
    simp
  rw [pathEval_congr p,read.2]
  rwa [neg_one_mul] at hv

theorem Seen.of_path (e : SheetMap i O J y s r l)
    (lim : Signed j c f y s v)
    {b : (cochain ℂ W).E 1}
    (read : ∀ {x₀ x₁ : W} (γ : Path x₀ x₁),
      pathEval (γ.map r.continuous) a = pathEval γ b ∧
      pathEval (γ.map l.continuous) a = -pathEval γ b)
    (path : ∃ (x₀ x₁ : W) (γ : Path x₀ x₁),
      (∀ t, J (γ t) = O (f (0,1) t)) ∧ pathEval γ b = v) :
    Seen j c i a f := by
  obtain ⟨x₀,x₁,γ,eq,rfl⟩ := path
  exact Seen.of_sheet e lim γ eq (read γ)

theorem Seen.of_potential (e : SheetMap i O J y s r l)
    (lim : Signed j c f y s v)
    {α : W → ℂ}
    (read : ∀ {x₀ x₁ : W} (γ : Path x₀ x₁),
      pathEval (γ.map r.continuous) a = α x₁ - α x₀ ∧
      pathEval (γ.map l.continuous) a = α x₀ - α x₁)
    {x₀ x₁ : W} (γ : Path x₀ x₁)
    (proj : ∀ t, J (γ t) = O (f (0,1) t))
    (h : α x₁ - α x₀ = v) :
    Seen j c i a f := by
  apply Seen.of_sheet e lim γ proj
  rw [← h,neg_sub]
  exact read γ

end JSP1045.Prym.Near.Vary
#print axioms JSP1045.Prym.Near.Vary.Seen.of_sheet
end

