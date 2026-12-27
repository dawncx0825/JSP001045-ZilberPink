import JSP1045.SliceTests
import JSP1045.DiffFinal

noncomputable section
namespace JSP1045.HallTile
open AlgebraicGeometry CategoryTheory Set Matrix Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open Cell Geo MumfordTate SFT PanelGauge
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
open OAI.AlgebraicGeometry.ZilberPink.Period
open OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration
open BettiFrame.Family

open BettiFrame FlagGeneration CurveDetection
attribute [local instance] Tangent.Edge.current

theorem semi_from_slices [CurveCriterion] (live : Availability.Live)
    (tests : SliceCriteria) : SemiabelianTarget :=
  semi_from_growth_arithmetic live fun J Q y hi inj G d x pres =>
    (tests J Q y hi inj G d x pres).reduce hi

end JSP1045.HallTile
#print axioms JSP1045.HallTile.semi_from_slices
