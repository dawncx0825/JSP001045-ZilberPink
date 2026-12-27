import JSP1045.PrymFocusResidue
import JSP1045.PrymFocusRows
import JSP1045.PrymFaceKernel

/-! The full period quotient is the cokernel of the specialized algebraic residue. -/
noncomputable section
set_option maxHeartbeats 490000
namespace JSP1045.Prym.LogChange
open Matrix Function Filter _root_.Topology
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems IteratedPeriods MumfordTate.Spec
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric Transport
open Lattice.Chart FlagGeneration.CurveDetection Disk
local notation "η" => algebraMap ℚ ℂ
variable [Current] {S T : Hall} {α : Type} [Fintype α]
    {n : Type} [DecidableEq n] [Fintype n]
    {B : FreeBase (hallChart S) α} {V : Coeff B.star.U.H n}
    {R : Model B.toCurveInduction V} (L : LogChange B V R)
    {j : Hom L.J B.Y.H} {W : Coeff B.star.U.H (Fin 2)}
    {M : Matrix (Fin 2) (Fin 2) ℂ} {E : GL (Fin 2) ℂ}

variable {m : Type} [Fintype m] [DecidableEq m] {f : Pass T L.J}
    {A : T.Mark → Matrix m (n × Fin 2) ℂ}
    (G : Bank.Rows (b := B.toCurveInduction) (j.comp f.toHom) (R.pair W) A)

include G in
theorem rows_kernel (h : L.Focus j) (gv : V.Good) (nm : IsNilpotent M)
    (hw : ∀ y : B.Y.Pt, y B.t = 0 → FaceLimit B.toCurveInduction y W.P M E)
    (rel : M * E.val = E.val * Cusp.N) (s : T.Mark) :
    (A s).mulVecLin.ker = (h.residue.map (L.J.eval (f.lift s))).mulVecLin.range := by
  obtain ⟨U,P,nil,res,face⟩ := L.pair_face h gv hw (f.pt (T.loc s))
  rw [f.eval_lift]
  change _ = (h.residue.map (f.pt (T.loc s)).toRingHom).mulVecLin.range
  rw [h.specialize]
  exact (G.img s).kernel_of_limit G.eq (G.onto s) (G.ker s) (G.arc s)
    (isNilpotent_kroneckerSum nil nm) face _ _ (intertwine res rel)

end JSP1045.Prym.LogChange
#print axioms JSP1045.Prym.LogChange.rows_kernel
