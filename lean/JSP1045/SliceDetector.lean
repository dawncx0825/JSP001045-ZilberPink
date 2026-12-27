import JSP1045.SliceEmbed
import JSP1045.SliceUpper
import JSP1045.SliceWeights

/-! Only an injection into a suitably framed boundary system is needed.
There are no growth, connection or Frobenius assumptions. -/
noncomputable section
namespace JSP1045.HallTile
open AlgebraicGeometry CategoryTheory Function Module SFT
open OAI.NumberTheory.Transcendence Groups Cell PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
open BettiFrame BettiFrame.Family
attribute [local instance] Tangent.Edge.current
attribute [local instance high] RemainingTests._proof_1

set_option maxHeartbeats 850000 in
theorem arithmetic_from_embedding (test : CurveEmbedding) : GrowthAndArithmetic := by
  intro H P y hi inj G d x pres L g Q z a n m dR V pg comm lat frame int bet
  have up := growth_test H P y hi inj G d x pres L g Q z a n m dR V pg comm lat frame int bet
  refine ⟨fun hv => PanelGrowth.SemiBound.upper hv (up hv),?_⟩
  intro hv K u C D J f i b pu et fin surj good
  have df := (DenseFinite.principal pu).comp (DenseFinite.cover fin surj)
  obtain ⟨B,v,pv,ic,hc⟩ := curves_over pres inj g pg a comm (u.comp f) df
  have sub := hc.inside frame ic test
  rw [Panel.pull_comp] at sub
  have real := sub.sub (V := V.pull (u.comp f)) (DenseFinite.principal pv)
    (.id _) Panel.Map.mono_id
  have w := FrobWeight.weight (Q := Q) frame b
  exact InBoundary.measured (g.le hi) u C D f b good w real

theorem semi_from_embedding (live : Availability.Live)
    (test : CurveEmbedding) : SemiabelianTarget :=
  semi_from_growth_arithmetic live (arithmetic_from_embedding test)

end JSP1045.HallTile
#print axioms JSP1045.HallTile.semi_from_embedding
