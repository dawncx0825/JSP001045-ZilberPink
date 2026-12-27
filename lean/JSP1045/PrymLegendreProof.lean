import JSP1045.PrymLegendre
import JSP1045.PrymSourceProof
import JSP1045.MarkArtin
import JSP1045.MarkRealization

/-! Discharge the geometric, arithmetic and regularity hypotheses for
the Legendre coefficient. -/
namespace JSP1045.Prym
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink
open JSP1045.BettiFrame

private theorem anRegular : Betti.AnRegular :=
  @Betti.AnRegular.assemblyStep
    (@Geo.SATopology.assemblyStep
      (@Effective.DNF.assemblyStepQE Effective.EffQE.assemblyStep))

theorem legendre_complete : Coefficients.LegendreExistence :=
  @legendre inputComparison inputExtraction anRegular MarkArtin.laws inputResolution
    (@familyRules inputMixed inputLog inputFrame MarkArtin.laws)

end JSP1045.Prym
#print axioms JSP1045.Prym.legendre_complete
