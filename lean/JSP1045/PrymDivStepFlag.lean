import JSP1045.PrymDivAntiFlag
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 47500
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Matrix Function Module SFT
open OAI.NumberTheory.Transcendence Cell PeriodBounds GeometricFamilies MarkedSystems Geo
open OAI.AlgebraicGeometry.ZilberPink Coefficients

attribute [local irreducible] CxSh.god CxSh.sectionCx Cx.H Cx.Hom.H
  CxSh.Arrow.onSection CxSh.Arrow.rg CxSh.intoRsections
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  Cell.periodN Cell.F Cell.coh
variable {J : Hall} {k : ℕ}
    {Y : SchFT J.A} {l : Y ⟶ Y} {V : Coeff J (Fin k)}
    {A : Type} [CommRing A] {σ : J.A →+* A} {W : SchFT A}
    (b : Cart (Sp.map σ) W Y) {N : AntiMarking Y l V.toArithmeticSystem}

def periodStep (t : A →+* ℂ) (X : Cell (SchFT A)) (Z : Cell (SchFT ℂ))
    (a : Cell.Along Z X (Sp.map t)) (v : X.HB (Sp.pt t) ℂ 1) : Prop :=
  a.pullB ℂ 1 (hol_pt_comp (RingHom.id_comp t)) v ∈ Z.F (.id ℂ) 1 1

theorem periodStep.of_anti [Geo.Comparison] (t : A →+* ℂ)
    (X : Cell (SchFT A)) (Z : Cell (SchFT ℂ)) (a : Cell.Along Z X (Sp.map t))
    (δ : X ⟶ X) (d : Z ⟶ Z) (comm : a.Comm a d δ) (z : X.HN 1)
    (hz : Z.period (.id ℂ) 1 (Z.fromN 1 (a.pullN 1 z)) ∈ Z.F (.id ℂ) 1 1) :
    periodStep t X Z a (X.periodN t 1 z - Cell.pullB (Sp.pt t) ℂ 1 δ (X.periodN t 1 z)) := by
  refine anti_flag t (X := X) (Z := Z) a δ d comm (X.periodN t 1 z) ?_
  rw [a.pullB_periodN_complex z]
  exact hz

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.periodStep.of_anti
