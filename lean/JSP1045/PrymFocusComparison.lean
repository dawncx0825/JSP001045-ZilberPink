import JSP1045.PrymFocusPanel
import JSP1045.PrymDivCartesian
import JSP1045.PrymClockRelation

/-! Construct all the links, including arithmetic transport on every
edge, and both growth estimates for the interior coefficient. -/
noncomputable section
set_option maxHeartbeats 830000
namespace JSP1045.Prym
open Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Period Jacobi Coefficients FlagGeneration.CurveDetection
open HallTile MumfordTate.Spec Lattice.Chart Tangent Transport
attribute [local instance] Tangent.Edge.current
variable [GeometricPeriods.Tin] {S : Hall} {α : Type} [Fintype α]
    {n : Type} [DecidableEq n] [Fintype n]
    {B : FreeBase (hallChart S) α} {V : Coeff B.star.U.H n}
    {R : Model B.toCurveInduction V} (L : LogChange B V R)
    {j : Hom L.J B.Y.H} {W : Coeff B.star.U.H (Fin 2)}
    {M : Matrix (Fin 2) (Fin 2) ℂ} {E : GL (Fin 2) ℂ}

def Compared (L : LogChange B V R) (W : Coeff B.star.U.H (Fin 2)) : Prop :=
  ∃ (T : Hall) (f : Pass T L.J) (C : FreeBase (hallChart T) α)
    (d : Hom C.Y.H L.C.Y.H) (a : Pass C.star.U.H L.C.star.U.H)
    (D : GL (n × Fin 2) C.star.U.A) (m : ℕ) (Y : Panel 2 T (Fin m)),
    f.Pointed ∧ f.Principal ∧ L.C.Cartesian f.toHom C d a ∧
    ShiftGE (V.tensor W).plus.grade (V.tensor W).plus.grade 0 D.val ∧
    Continuous Y.P ∧ Comparison Y C.toCurveInduction
      ((((V.tensor W).plus.pull L.a).pull a).basisChange D)

theorem LogChange.compared (h : L.Focus j) (gv : V.Good) (gw : W.Good)
    (wt : (V.tensor W).plus.w = 0) (nm : IsNilpotent M)
    (hw : ∀ y : B.Y.Pt, y B.t = 0 → FaceLimit B.toCurveInduction y W.P M E)
    (rel : M * E.val = E.val * Cusp.N) (along : Along B.toCurveInduction W) :
    Compared L W := by
  obtain ⟨T,f,m,Y,pt,pr,c,⟨s⟩⟩ := L.full_single h gv gw wt nm hw rel
  obtain ⟨C,d,a,ca⟩ := L.C.cartesian f.toHom pr.etale
  obtain ⟨D,fil,eq⟩ := L.tensor_frame W a
  refine ⟨T,f,C,d,a,D,m,Y,pt,pr,ca,fil,c,?_,?_⟩
  · intro p hp z hz y lim rat
    exact L.mild gv along ca _ eq (p := p) (z := z) (y := y) ⟨hp,hz,lim,rat⟩
  exact L.edges_of_one ca h gv gw c s D eq

open AlgebraicGeometry CategoryTheory SFT
theorem MarkedSmoothing.compared {K : Hall} {X : SNC K.A} {ι : Type}
    {w : ι → (base (Sp K.A) ⟶ X.U)} {N : ℕ} (Z : MarkedSmoothing X w N)
    {V : Coeff Z.C.star.U.H n} {R : Model Z.C.toCurveInduction V}
    (L : LogChange Z.C V R) {j : Hom L.J Z.C.Y.H} (h : L.Focus j)
    (gv : V.Good) (wt : (Z.coupled V).w = 0) (norm : Cusp.Normalized Z.ell)
    (F : Factor Z.C.star.U.H) : Compared L (F.coeff (Z.ell.pull Z.leg)) := by
  obtain ⟨T,E,β,-,sq,rel,-,-,faces⟩ := Z.clock_relation norm
  exact L.compared h gv (F.good (Z.spec.good.pull Z.leg)) wt ⟨2,sq⟩ faces rel (Z.along norm)

end JSP1045.Prym
#print axioms JSP1045.Prym.MarkedSmoothing.compared
