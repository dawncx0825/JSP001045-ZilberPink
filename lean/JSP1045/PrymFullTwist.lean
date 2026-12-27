import JSP1045.PrymFocusCharacter

/-! Reuse the same rational Hodge grading after a scalar character twist. -/
noncomputable section
set_option maxHeartbeats 680000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory SFT Matrix
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Period Jacobi Coefficients FlagGeneration.CurveDetection
open HallTile MumfordTate.Spec Lattice.Chart Tangent Transport
attribute [local instance] Tangent.Edge.current
variable [GeometricPeriods.Tin] {K : Hall} {X : SNC K.A} {ι : Type}
    {w : ι → (base (Sp K.A) ⟶ X.U)} {N k : ℕ} {Z : MarkedSmoothing X w N}
    (Y : MarkedSmoothing X w N)
    {V : Coeff Y.C.star.U.H (Fin k)} {R : Model Y.C.toCurveInduction V}
    (L : LogChange Y.C V R) {j : Hom L.J Y.C.Y.H}

theorem MarkedSmoothing.full_grades (h : L.Focus j)
    (gv : V.Good) (grades : ∀ i, 0 ≤ V.grade i ∧ V.grade i ≤ 1) (wt : (Y.coupled V).w = 0)
    (norm : Cusp.Normalized Y.ell) (F : Factor Y.J) : L.FullyCompared j (Y.clockPanel F) := by
  obtain ⟨T,E,β,-,sq,rel,-,-,faces⟩ := Y.clock_relation norm
  have gw : (Y.clockPanel F).Good := Factor.good _ (Y.spec.good.pull Y.leg)
  exact L.fully_compared h gv gw wt ⟨2,sq⟩ faces rel (Y.along norm) grades
    (congrFun Y.spec.grade 0) (congrFun Y.spec.grade 1) (L.frame_regular h (gv.tensor gw).plus)

theorem MarkedSmoothing.twist_span (C F : Factor Y.J)
    (h : FullVerticalSpan (L.C.x.comp L.C.star.loc) ((Y.coupled V).pull L.a).toArithmeticSystem) :
    FullVerticalSpan (L.C.x.comp L.C.star.loc)
      ((((C.first Y.C V).tensor (Y.clockPanel F)).plus.pull L.a).toArithmeticSystem) := h

end JSP1045.Prym
#print axioms JSP1045.Prym.MarkedSmoothing.full_grades
