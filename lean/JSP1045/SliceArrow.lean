import JSP1045.SliceLeads
import JSP1045.MarkRail

noncomputable section
namespace JSP1045.BettiFrame.Family

open AlgebraicGeometry CategoryTheory Matrix Module
open OAI.NumberTheory.Transcendence Cell PeriodBounds GeometricFamilies MarkedSystems
  IteratedPeriods Geo

variable {p : ℕ} [Fact p.Prime] {H : Hall} {n l : Type} [Fintype n] [Fintype l]
    [DecidableEq n] [DecidableEq l] {X Y : Cell (SchFT H.A)} {i : ℤ}
    {m : Marking H n X i} {k : Marking H l Y i}
    {d : Basis n H.A (X.HN i)} {d' : Basis l H.A (Y.HN i)}
    {R : Panel p H n} {S : Panel p H l}

theorem slice_keeps [Geo.Mixed] {A : Type} [CommRing A]
    {U V : Cell (SchFT A)} (i : ℤ) (s : A →+* ℂ) (f : V ⟶ U) :
    Keeps s s (pullB _ ℚ i f) (pullN i f) where
  mhs h h' a := fits_pull s f h h' a
  period h h' a b := h.square h' a b (pullB _ ℂ i f)
    (fun x => postS_pullS _ _ (algebraMap ℚ ℂ).toAddMonoidHom f x) (period_pull f s)

theorem slice_arrow [Geo.Mixed] [BettiMarkingLaws] [ConnectingMapLaws]
    (hR : m.DefinesPeriodFrame d R) (hS : k.DefinesPeriodFrame d' S)
    (f : Y ⟶ X) (s : H.Mark) (inj : Function.Injective (pullB (H.seat (H.loc s)) ℚ i f)) :
    ∃ g : Panel.Map R S, g.Mono ∧ Expresses g.dR (pullN i f ∘ d) d' ∧
      ∀ t, Expresses g.β (pullB _ ℚ i f ∘ m.b t) (k.b t) := by
  exact slice_arrow_of_keeps hR hS f (fun t => slice_keeps _ _ f) s inj

end JSP1045.BettiFrame.Family
#print axioms JSP1045.BettiFrame.Family.slice_arrow
