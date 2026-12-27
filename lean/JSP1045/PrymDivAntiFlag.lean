import JSP1045.PrymDivMeasureAnti
import JSP1045.PrymDivFromGlobal

/-! A holomorphic global differential on the covering curve gives
a vector of the first Hodge step in the anti-invariant frame. -/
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

private theorem linear_flag {E F : Type} [AddCommGroup E] [AddCommGroup F]
    [Module ℂ E] [Module ℂ F] (A : E →ₗ[ℂ] F) (d : E →ₗ[ℂ] E)
    (B : F →ₗ[ℂ] F) (D : Submodule ℂ F) (v : E)
    (e : B (A v) = A (d v)) (h : A v ∈ D) (hd : B (A v) ∈ D) :
    A (v - d v) ∈ D := by
  rw [map_sub,← e]
  exact D.sub_mem h hd

theorem anti_flag [Geo.Comparison] (t : A →+* ℂ)
    {X : Cell (SchFT A)} {Z : Cell (SchFT ℂ)} (a : Cell.Along Z X (Sp.map t))
    (δ : X ⟶ X) (d : Z ⟶ Z) (comm : a.Comm a d δ)
    (v : X.HB (Sp.pt t) ℂ 1)
    (hv : a.pullB ℂ 1 (hol_pt_comp (RingHom.id_comp t)) v ∈ Z.F (.id ℂ) 1 1) :
    a.pullB ℂ 1 (hol_pt_comp (RingHom.id_comp t)) (v - pullB (Sp.pt t) ℂ 1 δ v) ∈
      Z.F (.id ℂ) 1 1 := by
  let w := hol_pt_comp (RingHom.id_comp t)
  exact linear_flag (E := X.HB (Sp.pt t) ℂ 1) (F := Z.HB (Sp.pt (.id ℂ)) ℂ 1)
    (a.pullB ℂ 1 w) (Cell.pullB (Sp.pt t) ℂ 1 δ) (Cell.pullB (Sp.pt (.id ℂ)) ℂ 1 d)
    (Z.F (.id ℂ) 1 1) v (comm.pullB ℂ 1 w v) hv
    (Cell.pullB_mem_F (X := Z) (Y := Z) (s := .id ℂ) (i := 1) (p := 1) d hv)

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.anti_flag
