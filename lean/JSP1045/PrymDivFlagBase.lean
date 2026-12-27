import JSP1045.PrymDivStepFlag
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 56000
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


variable {K : Type} [Field K]
def splitValue (t : A →+* ℂ) (X : Cell (SchFT A)) (d : X ⟶ X) (z : X.HN 1) :
    X.HB (Sp.pt t) ℂ 1 :=
  X.periodN t 1 z - Cell.pullB (Sp.pt t) ℂ 1 d (X.periodN t 1 z)

def liftedFlag (t : A →+* ℂ) (X : Cell (SchFT A)) (v : X.HB (Sp.pt t) ℂ 1)
    (r : A →+* K) (s : K →+* ℂ) (h : s.comp r = t)
    (Z : Cell (SchFT K)) (a : Cell.Along Z X (Sp.map r)) : Prop :=
  a.pullB ℂ 1 (hol_pt_comp h) v ∈ Z.F s 1 1

theorem liftedFlag.of_anti [Geo.Comparison]
    (t : A →+* ℂ) (X : Cell (SchFT A)) (δ : X ⟶ X) (z : X.HN 1)
    (r : A →+* K) (s : K →+* ℂ) (h : s.comp r = t)
    (Z : Cell (SchFT K)) (a : Cell.Along Z X (Sp.map r)) (d : Z ⟶ Z)
    (comm : a.Comm a d δ)
    (hz : Z.period s 1 (Z.fromN 1 (a.pullN 1 z)) ∈ Z.F s 1 1) :
    liftedFlag t X (splitValue t X δ z) r s h Z a := by
  have hv : a.pullB ℂ 1 (hol_pt_comp h) (X.periodN t 1 z) ∈ Z.F s 1 1 := by
    rw [← a.periodN_pullN h z,periodN_field]
    exact hz
  unfold liftedFlag splitValue
  rw [map_sub,← comm.pullB ℂ 1 (hol_pt_comp h)]
  exact (Z.F s 1 1).sub_mem hv (Cell.pullB_mem_F d hv)

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.liftedFlag.of_anti
