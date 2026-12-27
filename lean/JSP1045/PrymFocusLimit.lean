import JSP1045.PrymFocusedHodge
import JSP1045.PrymCarryLocal

/-! Compute simultaneous limits before pulling to any further chart.
The pair is only assumed good in its original frame. -/
noncomputable section
set_option maxHeartbeats 420000
namespace JSP1045.Prym.LogChange
open Matrix Function Filter _root_.Topology
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems IteratedPeriods MumfordTate.Spec
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric Transport
open Lattice.Chart FlagGeneration.CurveDetection Disk
open scoped Kronecker unitInterval
local notation "η" => algebraMap ℚ ℂ
variable {S T : Hall} {α : Type} [Fintype α]
    {n : Type} [DecidableEq n] [Fintype n]
    {B : FreeBase (hallChart S) α} {V : Coeff B.star.U.H n}
    {R : Model B.toCurveInduction V} (L : LogChange B V R)
    {j : Hom L.J B.Y.H} {W : Coeff B.star.U.H (Fin 2)}
    {M : Matrix (Fin 2) (Fin 2) ℂ} {E : GL (Fin 2) ℂ}

theorem pair_face (h : L.Focus j) (gv : V.Good)
    (hw : ∀ y : B.Y.Pt, y B.t = 0 → FaceLimit B.toCurveInduction y W.P M E)
    (x : L.J.Pt) :
    ∃ (U : GL n ℚ) (A : GL n ℂ), IsNilpotent (logTurn U) ∧
      θ • (A.val * R.residue (j.pt x)) = logTurn U * A.val ∧
      FaceLimit B.toCurveInduction (j.pt x) (R.pair W).P (kroneckerSum (logTurn U) M)
        (tatePeriodUnit⁻¹ • glTens (A,E)) := by
  obtain ⟨y,hy,e⟩ := h.lift x
  have nz : j.pt x R.L.a ≠ 0 := by
    rw [← e]; exact (L.unit.map y.toRingHom).ne_zero
  have t : j.pt x B.t = 0 := by change x (j.ψ B.t) = 0; rw [h.2.1,map_zero]
  obtain ⟨U,A,nil,res,r⟩ := R.face gv t nz
  have a : FaceLimit B.toCurveInduction (j.pt x) R.localCoeff.P (logTurn U) A := by
    intro p z k
    obtain ⟨F,l⟩ := r k
    refine ⟨F,l.congr' ?_⟩
    have ok : ∀ᶠ i in 𝓝[>] (0:I), R.Valid (p i) :=
      ((Sol.continuous_apply R.L.a).continuousAt.tendsto.comp k.lim).eventually_ne nz
    filter_upwards [ok] with i hi
    rw [R.eq_valid hi]
  refine ⟨U,A,nil.map (RingHom.mapMatrix η),res,a.tensor (hw _ t) _ ?_⟩
  intro s
  rw [Model.pair,Coeff.plus_P_val,Coeff.tensor_P,glTens_val]

theorem pair_limits (h : L.Focus j) (f : Pass T L.J) (gv : V.Good) (nm : IsNilpotent M)
    (hw : ∀ y : B.Y.Pt, y B.t = 0 → FaceLimit B.toCurveInduction y W.P M E) :
    Bank.CenterLimits B.toCurveInduction (j.comp f.toHom) (R.pair W) := by
  intro s
  obtain ⟨U,A,nil,-,k⟩ := L.pair_face h gv hw (f.pt (T.loc s))
  exact ⟨_,_,isNilpotent_kroneckerSum nil nm,k⟩

end JSP1045.Prym.LogChange
#print axioms JSP1045.Prym.LogChange.pair_limits
