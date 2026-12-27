import JSP1045.ActualModel
import JSP1045.MarkInputs

/-! Unconditional existence of the marked charts and the outstanding
analytic and arithmetic tests for those charts. -/
noncomputable section
namespace JSP1045.HallTile
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Transcendence
open PeriodBounds.MarkedSystems SFT
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
open BettiFrame BettiFrame.Family

theorem charts {G : AGp (Sp ℂ)} {d : G.SemiData} {Y Z : Set (Points d)}
    (cy : ZC Y) (s : Z ⊆ Y) (iz : ZI Z) (cz : ZC Z) :
    ∃ (J : Hall) (Q : SNC J.A) (y : Option (Fin 1) → (SFT.base (Sp J.A) ⟶ Q.U))
      (x : Points d), Complex.I ∈ J.E ∧ Function.Injective J.a.toRingHom ∧ x ∈ Z ∧
      PresentsAt d Q y J.a x ∧ Nonempty (Model d Y Z Q y) := by
  have : Resolution := inputResolution
  exact actual_model cy s iz cz

def Tests : Prop :=
  ∀ (J : Hall) (Q : SNC J.A) (y : Option (Fin 1) → (SFT.base (Sp J.A) ⟶ Q.U)),
    Complex.I ∈ J.E → Function.Injective J.a.toRingHom →
    ∀ (G : AGp (Sp ℂ)) (d : G.SemiData) (x : Points d),
      PresentsAt d Q y J.a x → FamilyTests Q y

attribute [local instance] Tangent.Edge.current

theorem semi_from_tests (live : Availability.Live) (tests : Tests) : SemiabelianTarget := by
  apply semi_from_live live
  intro G d Y _ cy Z s iz cz
  obtain ⟨J,Q,y,x,hi,inj,_,pr,model⟩ := charts cy s iz cz
  exact ⟨J,Q,y,hi,model,tests J Q y hi inj G d x pr⟩

end JSP1045.HallTile
#print axioms JSP1045.HallTile.charts
#print axioms JSP1045.HallTile.semi_from_tests
