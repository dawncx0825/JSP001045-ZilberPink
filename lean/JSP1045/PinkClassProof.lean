import JSP1045.AdeleProduct
import JSP1045.PinkSeed

/-! The arithmetic input of the uniformization criterion, for all levels. -/
noncomputable section
namespace JSP1045.PinkBridge
open Set OAI.AlgebraicGeometry.ZilberPink Pink

theorem adelic_finite (D : Datum) (K : D.Level) : AdelicFinite K :=
  Adelic.finite_cosets D.P K

theorem class_numbers : ClassNumbers :=
  fun D => ⟨_,adelic_finite D (Classical.arbitrary D.P.Level)⟩

theorem double_finite (D : Datum) (K : D.Level) :
    (range (connectedComponent : Double D K → Set (Double D K))).Finite :=
  (class_iff_components D K).mp (adelic_finite D K)

end JSP1045.PinkBridge
open JSP1045.PinkBridge
#print axioms adelic_finite
#print axioms class_numbers
#print axioms double_finite
