import JSP1045.SliceGrowth
import JSP1045.SemiMono
import JSP1045.SliceArithmetic

/-! Upper growth for every actual marked chart of a complex
semiabelian variety, including nonaffine fibers. -/
noncomputable section
namespace JSP1045.HallTile
open AlgebraicGeometry CategoryTheory Function Module SFT
open OAI.NumberTheory.Transcendence Groups Cell PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
open BettiFrame BettiFrame.Family

attribute [local instance high] RemainingTests._proof_1
set_option maxHeartbeats 760000 in
theorem growth_test : GrowthTest := by
  intro H P y hi inj G d x pres L g Q z a n m dR V pg comm lat frame int bet hv
  obtain ⟨K,e,pe,_,hc⟩ := curves_over pres inj g pg a comm (Pass.id L)
    (DenseFinite.principal Hom.Principal.id)
  have hc' : CurveAt Q z e := hc
  obtain ⟨J,u,pu,gr⟩ := hc'.growth pe frame
  apply PanelGrowth.Upper.principal_semi hv pu
  intro S _ _ _ v cv sv B hB
  exact (gr v cv sv B hB).1

end JSP1045.HallTile
#print axioms JSP1045.HallTile.growth_test
