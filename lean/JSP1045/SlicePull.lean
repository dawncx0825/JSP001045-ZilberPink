import JSP1045.SliceArrow
import JSP1045.SliceRail
import JSP1045.PrymBaseChange
import OAI.NumberTheory.Transcendence.MixedTate.Nori.MarkBetti

/-! A map of two marked families after a change of base.
Only absolute cohomology on one fiber requires an injection proof. -/
noncomputable section
namespace JSP1045.BettiFrame.Family
open AlgebraicGeometry CategoryTheory Function Module
open OAI.NumberTheory.Transcendence Cell PeriodBounds GeometricFamilies MarkedSystems Geo SFT

variable {p : ℕ} [Fact p.Prime] {H J : Hall} {n l : Type} [Fintype n] [Fintype l]
    [DecidableEq n] [DecidableEq l] {I : Type} [Finite I]
    {X : Cell (SchFT H.A)} {U T : SchFT J.A}
    {x : I → (base (Sp J.A) ⟶ U)} {z : I → (base (Sp J.A) ⟶ T)}
    {m : Marking H n X 1} {k : Marking J l (U.markCell x) 1}
    {d : Basis n H.A (X.HN 1)} {d' : Basis l J.A ((U.markCell x).HN 1)}
    {R : Panel p H n} {S : Panel p J l}

set_option maxHeartbeats 650000 in
theorem slice_after_pull [Geo.Mixed] [LogFam.EvalFacts] [BettiMarkingLaws]
    [ConnectingMapLaws] [MetricVelocity.Rules]
    (cx : Compatible X) (hR : m.DefinesPeriodFrame d R) (hS : k.DefinesPeriodFrame d' S)
    (g : Pass J H) {a : Along (T.markCell z) X (Sp.map g.ψ)} (ha : a.IsCart)
    (b : U ⟶ T) (hb : ∀ i, x i ≫ b = z i)
    (t : J.Mark) [PathConnectedSpace (U.pt (J.seat (J.loc t)))]
    (inj : Injective (pullB (J.seat (J.loc t)) ℚ 1 (singleMap b))) :
    ∃ q : (R.pull g).Map S, q.Mono := by
  obtain ⟨m',d₀,h₀⟩ := slice_base_frame cx hR g ha
    (Prym.base_change (K := H) (H := J) ha cx 1)
  let v := markCellMap (x := x) (y := z) b id hb
  have e : Injective (pullB (J.seat (J.loc t)) ℚ 1 v) :=
    injective_pull_mark _ ℚ (markMap x) (markMap_square b id hb) rfl surjective_id inj
  obtain ⟨q,mono,_⟩ := slice_arrow h₀ hS v t e
  exact ⟨q,mono⟩

end JSP1045.BettiFrame.Family
#print axioms JSP1045.BettiFrame.Family.slice_after_pull
