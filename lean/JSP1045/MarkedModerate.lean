import JSP1045.MarkArcs

/-! Growth criterion for the degree-one periods of a marked family.
Only individual relative path integrals require estimates, with no
uniformity across paths or across strata in the base. -/
noncomputable section
namespace JSP1045.PanelGrowth

open Set _root_.Topology Filter Matrix AlgebraicGeometry CategoryTheory Module SFT
open scoped unitInterval
open OAI.NumberTheory.Transcendence Geo Cell Betti
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Jacobi.GrowthData Coefficients

variable {B : Type} [Finite B] {H : Hall} {X : SchFT H.A} {y : B → (base (Sp H.A) ⟶ X)}
    {n : Type} [Fintype n] [DecidableEq n] {W : Panel 2 H n}

def PathBound (y : B → (base (Sp H.A) ⟶ X)) (d : (Cell.pair (markMap y)).HN 1) : Prop :=
  ∀ (a b : B) (V : Set H.Pt), SA univ (· ∈ V) →
    ∀ p : (t : V) → Path (markImage y t.val a) (markImage y t.val b),
    SA univ (fun z : V × I => (p z.1 z.2).val) →
    Continuous (fun z : V × I => (p z.1 z.2).val) →
    Maj (fun t : V => reading (markMap y) t.val
      (x := markPt (H.seat t.val) B a) (y := markPt (H.seat t.val) B b)
      (p t) ((Cell.pair (markMap y)).periodN t.val.toRingHom 1 d))

theorem marked_moderate [HBFinite] (q : Marking H n (Cell.pair (markMap y)) 1)
    (d : n → (Cell.pair (markMap y)).HN 1)
    (hp : ∀ s, FitsPeriod (X := Cell.pair (markMap y)) (i := 1) (H.seat (H.loc s)) (q.b s) d (W.P s))
    (hv : W.Sound) (hi : W.BettiIntegral)
    (pc : ∀ t, PathConnectedSpace (X.pt (H.seat t))) (b : B)
    (h : ∀ j, PathBound y (d j)) : Moderate W.P := by
  obtain ⟨A,_,P,sp,cov,p⟩ := mark_arcs y pc b
  refine PieceTests.moderate (H := H) (W := W) (q := q) (d := d) hv hi hp sp cov (fun a => ?_)
  obtain ⟨m,l,r,sr,cr,inj⟩ := p a
  refine ⟨m,⟨moving_tests (X := X) (D := markObj (Sp H.A) B) (n := n) (m := m) (H := H) (f := markMap y) (V := P a)
    (fun t _ => markPt (H.seat t.val) B b)
    (fun t i => markPt (H.seat t.val) B (l i)) r q d
    ?_ ?_ ?_ ?_ ?_⟩⟩
  · exact fun _ => (mark_cont (H := H) b).comp continuous_subtype_val
  · exact fun i => (mark_cont (H := H) (l i)).comp continuous_subtype_val
  · exact cr
  · exact inj
  intro i j
  have hf := h j b (l i) (P a) (sp a) (fun z => r z i) (sr i) (cr i)
  with_reducible exact hf

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.marked_moderate
