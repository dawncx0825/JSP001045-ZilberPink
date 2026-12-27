import JSP1045.PrymFocusFits
import JSP1045.PrymDivCurveGrade
import JSP1045.PrymDivClockAll

/-! Full algebraic and analytic regularity, Hodge flags, arithmetic
edges and clock action, for the Prym realization of the smooth family. -/
noncomputable section
set_option maxHeartbeats 680000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory SFT Matrix
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Period Jacobi Coefficients FlagGeneration.CurveDetection
open HallTile MumfordTate.Spec Lattice.Chart Tangent Transport
attribute [local instance] Tangent.Edge.current
variable [GeometricPeriods.Tin] [Geo.Mixed] {K : Hall} {X : SNC K.A} {ι : Type}
    {w : ι → (base (Sp K.A) ⟶ X.U)} {N k : ℕ} {Z : MarkedSmoothing X w N}
    (Y : MarkedSmoothing X w N)
    {V : Coeff Y.C.star.U.H (Fin k)} {R : Model Y.C.toCurveInduction V}
    (L : LogChange Y.C V R) {j : Hom L.J Y.C.Y.H}

theorem MarkedSmoothing.full (h : L.Focus j)
    (gv : V.Good) (src : Z.Source Y V) (wt : (Y.coupled V).w = 0)
    (norm : Cusp.Normalized Y.ell) (F : Factor Y.J) : L.FullyCompared j (Y.clockPanel F) := by
  obtain ⟨T,E,β,-,sq,rel,-,-,faces⟩ := Y.clock_relation norm
  have gw : (Y.clockPanel F).Good := Factor.good _ (Y.spec.good.pull Y.leg)
  exact L.fully_compared h gv gw wt ⟨2,sq⟩ faces rel (Y.along norm) src.grade_bounds
    (congrFun Y.spec.grade 0) (congrFun Y.spec.grade 1) (L.frame_regular h (gv.tensor gw).plus)

end JSP1045.Prym
#print axioms JSP1045.Prym.MarkedSmoothing.full
