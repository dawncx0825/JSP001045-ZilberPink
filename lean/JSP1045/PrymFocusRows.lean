import JSP1045.PrymFocusOrigin
import JSP1045.PrymFocusLimit
import JSP1045.PrymCarryFinish
import JSP1045.PrymSectionPanel

/-! Existence of the full continuously marked quotient over any
pullback of the focused section. -/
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

theorem continuous_rows (h : L.Focus j) (f : Pass T L.J)
    (gv : V.Good) (gw : W.Good) (nm : IsNilpotent M)
    (hw : ∀ y : B.Y.Pt, y B.t = 0 → FaceLimit B.toCurveInduction y W.P M E) :
    ∃ (m : ℕ) (A : T.Mark → Matrix (Fin m) (n × Fin 2) ℂ)
      (_ : Bank.Rows (b := B.toCurveInduction) (j.comp f.toHom) (R.pair W) A), Continuous A := by
  have lim := L.pair_limits h f gv nm hw
  obtain ⟨N,C,nil,faces⟩ := lim T.zero
  obtain ⟨m,P,I,s,k⟩ := L.origin h (f.pt (T.loc T.zero)) (gv.tensor gw).plus nil faces
  obtain ⟨A,G,u,K,g,-⟩ := Bank.global_rows (R.pair_equiv W gv gw) lim I s k (L.zero_comp h.2.1 f)
  exact ⟨m,A,G,g.continuous⟩

variable {m : Type} [Fintype m] [DecidableEq m] {f : Pass T L.J}
    {A : T.Mark → Matrix m (n × Fin 2) ℂ}
    (G : Bank.Rows (b := B.toCurveInduction) (j.comp f.toHom) (R.pair W) A)

theorem frame_of_split (h : L.Focus j) (good : (V.tensor W).plus.Good)
    (wt : (V.tensor W).plus.w = 0) (c : Continuous A)
    (dR : Matrix m (n × Fin 2) T.A) (split : Matrix (n × Fin 2) m T.A)
    (right : dR * split = 1)
    (fix : ∀ s, A s * split.map (T.eval s) * dR.map (T.eval s) = A s) :
    ∃ F : G.Frame, F.dR = dR ∧ F.split = split := by
  choose Y flag weight using fun s => L.pair_hodge h (f.pt (T.loc s)) good wt
    (G.img s) (G.onto s) (G.ker s)
  exact ⟨⟨c,Y,weight,fun s p => congrFun (flag s) p,dR,split,right,fix⟩,rfl,rfl⟩

end JSP1045.Prym.LogChange
#print axioms JSP1045.Prym.LogChange.continuous_rows
#print axioms JSP1045.Prym.LogChange.frame_of_split
