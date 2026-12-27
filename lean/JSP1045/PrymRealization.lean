module
public import JSP1045.PrymCriterion
public import JSP1045.PrymSmoothing
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.Generation
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction.Existence
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.InductionTheorem

/-! The arithmetic endpoint of the smoothing construction.
This theorem needs curve detection, not a Pink system or a CM hypothesis. -/
@[expose] public section
noncomputable section
namespace JSP1045.Prym

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Groups
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration FlagRealization CurveDetection
open Period Jacobi Coefficients Tangent Transport DegreeEstimates

variable [Current]

theorem induction_available : InductionAvailable := by
  have : Coefficients.EtaleInduction := Coefficients.inducing
  exact Jacobi.inductionAvailable

variable [HodgeMetric.Rules] [CurveCriterion]

theorem Smoothing.native {S : Hall} {k : FI} {Y : Panel 2 S k} {b : CurveInduction S}
    {n r : Type} [DecidableEq n] [Fintype n] [DecidableEq r] [Fintype r]
    [Nonempty n] [Nonempty r] {L : Coeff b.star.U.H (n × r)}
    (h : Smoothing Y b L) (i : Complex.I ∈ S.E) (fr : Framed Y) :
    Boxed Y (Native RealizableData) := by
  have := induction_available
  exact h.boxed i fr (GeometricDetection.generationCriterion RealizableData realize)

end JSP1045.Prym
#print axioms JSP1045.Prym.Smoothing.native
