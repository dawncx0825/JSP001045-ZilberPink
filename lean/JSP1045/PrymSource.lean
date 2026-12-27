module
public import JSP1045.PrymReady

noncomputable section
namespace JSP1045.Prym
open OAI.NumberTheory.Transcendence AlgebraicGeometry Cell IteratedPeriods
open PeriodBounds.MarkedSystems

/-- A period frame on a fixed family, together with its integral
realizations after arbitrary substitution into a marked affine base. -/
public structure FamilySource {ι : Type} {B : RationalPrincipalOpen ι}
    (X : CohomologyFamily B) : Prop extends PeriodTest X where
  chart {H : Hall} (d : B.R →+* H.A) :
    ∃ (Y : Cell (SchFT H.A)) (f : Along Y X.cell (Sp.map d)),
      f.IsCart ∧ ∀ (e : X.Frame (Fin 2)), PreparedFamily (H := H) X f e

end JSP1045.Prym
