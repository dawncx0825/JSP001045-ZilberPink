import JSP1045.PrymDivJoint
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Panels
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SubspaceSystems

/-! Comparison of the transport of Betti classes in a cell with the
arithmetic system's rational monodromy, directly on a lifted loop. -/
noncomputable section
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Scheme SFT
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Betti Matrix Module
open scoped unitInterval

variable {H : Hall} {n k : Type} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    {X : Cell (SchFT H.A)} {i : ℤ} {m : Marking H n X i}
    {R : ArithmeticSystem 2 H n}

private lemma ev_remark {f : C(I, (Sp H.A).pt ℂ)} {y z : H.Pt}
    (t : I) (a : f t = H.seat y) (e : y = z) (u : X.probeB f ℚ i) :
    X.evB ℚ i f t (a.trans (congrArg H.seat e)) u =
      Marking.remark e (X.evB ℚ i f t a u) := by cases e; rfl

theorem frame_loop (h : X.Stiff (SFT.anOver _) H.seat)
    (frame : m.DefinesArithmeticTransport R) (s : H.Mark)
    (q : Path (H.loc s) (H.loc s)) :
    Expresses (R.betti s s (.mk q)).val (h.tr ℚ i (.mk q) ∘ m.b s) (m.b s) := by
  let l := H.covering.liftPath q s q.source
  have hl (t : I) : H.loc (l t) = q t :=
    congrFun (H.covering.liftPath_lifts q s q.source) t
  have a : l 0 = s := H.covering.liftPath_zero ..
  have b : H.loc (l 1) = H.loc s := (hl 1).trans q.target
  let f := (H.seat.comp H.loc).comp l
  constructor
  intro j
  obtain ⟨u,hu⟩ := m.flat l j
  have hs : X.evB ℚ i f 0 (congrArg (H.seat.comp H.loc) a) u = m.b s j := by
    have t (z) (e : l 0 = z) :
        X.evB ℚ i f 0 (congrArg (H.seat.comp H.loc) e) u = m.b z j := by
      subst z
      exact hu 0
    exact t s a
  have ht : X.evB ℚ i f 1 (congrArg H.seat b) u = Marking.remark b (m.b (l 1) j) :=
    (ev_remark (X := X) (i := i) (f := f) 1 rfl b u).trans (congrArg (Marking.remark b) (hu 1))
  exact (congrArg (h.tr ℚ i (.mk q)) hs.symm).trans
    ((h.tr_ev ℚ i q f (.id I) (fun t => congrArg H.seat (hl t)) rfl rfl
      (e₀ := congrArg (H.seat.comp H.loc) a) (e₁ := congrArg H.seat b) u).trans
        (ht.trans (frame.shift _ _ b j)))

lemma frame_sub {Q : Panel 2 H k} {S : Panel 2 H n} (u : Q.Map S)
    (s : H.Mark) (q : Path (H.loc s) (H.loc s)) :
    (S.betti s s (.mk q)).val * u.β = u.β * (Q.betti s s (.mk q)).val :=
  u.toMap.shift_intertwines _ _ (H.covering.monodromy (.mk q) ⟨s,rfl⟩).prop

end JSP1045.Prym
#print axioms JSP1045.Prym.frame_loop
#print axioms JSP1045.Prym.frame_sub
