module
public import JSP1045.PrymLegendreExistence
public import JSP1045.PrymCalibration
public import JSP1045.PrymContinuity
public import JSP1045.PrymModel

/-! The square-parameter Legendre family on a punctured rational line.
The comparison uses analytic coordinates, integral markings and the
explicit Weierstrass period table. -/
public section
namespace JSP1045.Prym

open OAI.NumberTheory.Transcendence IteratedPeriods Legendre
open PeriodBounds.GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink

theorem legendre [Geo.Comparison] [Geo.Extraction] [Betti.AnRegular]
    [BettiMarkingLaws] [Resolution] (r : FamilyRules) : Coefficients.LegendreExistence := by
  have c := r.source Geometry.F rfl Geometry.E.scheme rfl
  refine Coefficients.Direct.exists_legendre c ?_ EllipticCohomologyFrame.Direct.calibration
  intro e U s
  have h := continuous_patch Geometry.F c.toPeriodTest Geometry.E.scheme rfl e s
  have cp : Continuous Geometry.place := continuous_pi fun _ => continuous_id
  exact h.comp cp.continuousOn (fun _ h => h)

end JSP1045.Prym
#print axioms JSP1045.Prym.legendre
