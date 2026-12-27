import JSP1045.PrymFullTwist
import JSP1045.PrymFullSpanCut
import JSP1045.PrymSlideSpan

/-! The graph is the only extra geometric input needed after the
source, coupled weight and central section have been fixed. In
particular an extra base character does not alter the span test. -/
noncomputable section
set_option maxHeartbeats 480000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory SFT Matrix
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Period Jacobi Coefficients FlagGeneration.CurveDetection
open HallTile MumfordTate.Spec Lattice.Chart Tangent Transport
attribute [local instance] Tangent.Edge.current
variable [GeometricPeriods.Tin] [Geo.Mixed] {K : Hall} {X : SNC K.A} {ι : Type}
    {w : ι → (base (Sp K.A) ⟶ X.U)} {N k : ℕ} {Z : MarkedSmoothing X w N}
    (Y : MarkedSmoothing X w N)
    {V : Coeff Y.C.star.U.H (Fin k)} {R : Model Y.C.toCurveInduction V}
    (L : LogChange Y.C V R) {j : Hom L.J Y.C.Y.H}
    {H : Hall} {l : Type} [Fintype l] [DecidableEq l] {M : Panel 2 H l}
    {v : Pass Y.J H}

theorem MarkedSmoothing.generate_focus (h : L.Focus j)
    (gv : V.Good) (src : Z.Source Y V) (wt : (Y.coupled V).w = 0)
    (norm : Cusp.Normalized Y.ell)
    (hd : ∀ x, X.U.π.rdim x = 1)
    (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero))))
    (minus : MinusAction Y.C.star.U.H Y.cov.curve Y.cov.flip V.toArithmeticSystem)
    (dv : DenseFinite v) (C : Factor Y.J)
    (diag : ∀ F : Factor Y.J, (L.twist C).OnFrames (L.twist_focus C h) (Y.clockPanel F) M v) :
    Generated M := by
  obtain ⟨F,clk⟩ := Y.clock_all norm
  have gw : (Y.clockPanel F).Good := Factor.good _ (Y.spec.good.pull Y.leg)
  have ga := C.good_first Y.C gv
  have eq := L.twist_focus C h
  have comp := Y.full_grades (V := C.first Y.C V) (R := C.model Y.C R)
    (L.twist C) eq ga src.grade_bounds wt norm F
  have span := Y.twist_span L C F (Y.slide_span hd pc V minus L.op L.pt L.slide)
  exact (L.twist C).generate (v := v) (j := j) (W := Y.clockPanel F)
    eq comp clk (diag F) dv ga gw wt span

end JSP1045.Prym
#print axioms JSP1045.Prym.MarkedSmoothing.generate_focus
