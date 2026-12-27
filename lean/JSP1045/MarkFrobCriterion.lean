import JSP1045.MarkFrobTest
import JSP1045.MarkFrobCoh

/-! Eliminate all comparison and local-class assumptions from the
geometric test. Only purity over the algebraic closures of finite
fields remains. -/
noncomputable section
namespace JSP1045.FrobWeight
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems

attribute [local instance] smooth_generic proper_bc local_class et_finite

theorem geometric_dyadic (pur : DyadicPurity) {H : Hall} (P : SNC H.A) :
    GeometricTest P := geometric_of P pur

end JSP1045.FrobWeight
#print axioms JSP1045.FrobWeight.geometric_dyadic
