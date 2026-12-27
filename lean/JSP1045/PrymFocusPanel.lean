import JSP1045.PrymPivotOpen
import JSP1045.PrymFocusKernel
import JSP1045.PrymSectionContinuous

/-! The actual full cokernel panel on a pointed principal open.
No matrix, family of rational projections, or limiting Hodge
structures are required as extra data. -/
noncomputable section
set_option maxHeartbeats 490000
namespace JSP1045.Prym.LogChange
open Matrix Function Filter _root_.Topology
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems IteratedPeriods MumfordTate.Spec
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric Transport
open Lattice.Chart FlagGeneration.CurveDetection Disk
variable [Current] [GeometricPeriods.Tin] {S : Hall} {α : Type} [Fintype α]
    {n : Type} [DecidableEq n] [Fintype n]
    {B : FreeBase (hallChart S) α} {V : Coeff B.star.U.H n}
    {R : Model B.toCurveInduction V} (L : LogChange B V R)
    {j : Hom L.J B.Y.H} {W : Coeff B.star.U.H (Fin 2)}
    {M : Matrix (Fin 2) (Fin 2) ℂ} {E : GL (Fin 2) ℂ}

theorem full_frame (h : L.Focus j) (gv : V.Good) (gw : W.Good)
    (wt : (V.tensor W).plus.w = 0) (nm : IsNilpotent M)
    (hw : ∀ y : B.Y.Pt, y B.t = 0 → FaceLimit B.toCurveInduction y W.P M E)
    (rel : M * E.val = E.val * Cusp.N) :
    ∃ (T : Hall) (f : Pass T L.J) (m : ℕ) (A : T.Mark → Matrix (Fin m) (n × Fin 2) ℂ)
      (G : Bank.Rows (b := B.toCurveInduction) (j.comp f.toHom) (R.pair W) A),
      f.Pointed ∧ f.Principal ∧ Nonempty G.Frame := by
  obtain ⟨T,f,pt,pr,p⟩ := Pivot.local_split h.residue
  obtain ⟨m,A,G,c⟩ := L.continuous_rows h f gv gw nm hw
  obtain ⟨d,q,r,w⟩ := p m A (G.surj T.zero) (L.rows_kernel G h gv nm hw rel)
  obtain ⟨F,-,-⟩ := L.frame_of_split G h (gv.tensor gw).plus wt c d q r w
  exact ⟨T,f,m,A,G,pt,pr,⟨F⟩⟩

theorem full_single (h : L.Focus j) (gv : V.Good) (gw : W.Good)
    (wt : (V.tensor W).plus.w = 0) (nm : IsNilpotent M)
    (hw : ∀ y : B.Y.Pt, y B.t = 0 → FaceLimit B.toCurveInduction y W.P M E)
    (rel : M * E.val = E.val * Cusp.N) :
    ∃ (T : Hall) (f : Pass T L.J) (m : ℕ) (Y : Panel 2 T (Fin m)),
      f.Pointed ∧ f.Principal ∧ Continuous Y.P ∧
      Nonempty (Bank.Single (b := B.toCurveInduction) (j.comp f.toHom)
        (L.zero_comp h.2.1 f) (R.pair W) Y) := by
  obtain ⟨T,f,m,A,G,pt,pr,⟨F⟩⟩ := L.full_frame h gv gw wt nm hw rel
  exact ⟨T,f,m,F.panel,pt,pr,F.panel_cont,⟨F.single⟩⟩

end JSP1045.Prym.LogChange
#print axioms JSP1045.Prym.LogChange.full_frame
#print axioms JSP1045.Prym.LogChange.full_single
