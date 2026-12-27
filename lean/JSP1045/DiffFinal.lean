import JSP1045.DiffRoute
import JSP1045.Residual

noncomputable section
namespace JSP1045.HallTile
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Transcendence
open PeriodBounds.MarkedSystems SFT
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
open BettiFrame BettiFrame.Family

def GrowthAndArithmetic : Prop :=
  ∀ (J : Hall) (Q : SNC J.A) (y : Option (Fin 1) → (SFT.base (Sp J.A) ⟶ Q.U)),
    Complex.I ∈ J.E → Function.Injective J.a.toRingHom →
    ∀ (G : AGp (Sp ℂ)) (d : G.SemiData) (x : Points d),
      PresentsAt d Q y J.a x → RemainingTests Q y

attribute [local instance] Tangent.Edge.current

private theorem reg : Betti.AnRegular :=
  @Betti.AnRegular.assemblyStep
    (@Geo.SATopology.assemblyStep (@Effective.DNF.assemblyStepQE (@Effective.EffQE.assemblyStep)))

theorem semi_from_growth_arithmetic (live : Availability.Live)
    (tests : GrowthAndArithmetic) : SemiabelianTarget := by
  have := inputMixed
  have := inputLog
  have := MarkArtin.laws
  have := inputFrame
  have := inputResolution
  have := inputExtraction
  have := reg
  apply semi_of_strata
  intro G d Y _ cy Z s iz cz
  obtain ⟨J,Q,y,x,hi,inj,_,pr,model⟩ := charts cy s iz cz
  exact ⟨J,Q,y,model,(tests J Q y hi inj G d x pr).equip hi ⟨Prym.certified,Prym.service live⟩⟩

end JSP1045.HallTile
#print axioms JSP1045.HallTile.semi_from_growth_arithmetic
