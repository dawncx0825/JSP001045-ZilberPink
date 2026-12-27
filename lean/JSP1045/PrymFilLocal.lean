import JSP1045.PrymDivTensorMark
import JSP1045.PrymFocusPanel

/-! Retain the single-factor marked limit at each point of a
focused chart. This is the local Prym factor of pair_face. -/
noncomputable section
set_option maxHeartbeats 340000
namespace JSP1045.Prym.LogChange
open Matrix Function Filter _root_.Topology
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems IteratedPeriods MumfordTate.Spec
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric Transport
open Lattice.Chart FlagGeneration.CurveDetection Disk
open scoped unitInterval
local notation "η" => algebraMap ℚ ℂ
variable {S : Hall} {α : Type} [Fintype α]
    {n : Type} [DecidableEq n] [Fintype n]
    {B : FreeBase (hallChart S) α} {V : Coeff B.star.U.H n}
    {R : Model B.toCurveInduction V} (L : LogChange B V R)
    {j : Hom L.J B.Y.H}

theorem local_limit (h : L.Focus j) (gv : V.Good) (x : L.J.Pt) :
    ∃ (N : Matrix n n ℂ) (A : GL n ℂ), IsNilpotent N ∧
      FaceLimit B.toCurveInduction (j.pt x) R.localCoeff.P N A := by
  have nz : j.pt x R.L.a ≠ 0 := (h.unit.map x.toRingHom).ne_zero
  have t : j.pt x B.t = 0 := by change x (j.ψ B.t) = 0; rw [h.2.1,map_zero]
  obtain ⟨U,A,nil,_,r⟩ := R.face gv t nz
  refine ⟨logTurn U,A,nil.map (RingHom.mapMatrix η),?_⟩
  intro p z k
  obtain ⟨F,l⟩ := r k
  refine ⟨F,l.congr' ?_⟩
  have ok : ∀ᶠ i in 𝓝[>] (0:I), R.Valid (p i) :=
    ((Sol.continuous_apply R.L.a).continuousAt.tendsto.comp k.lim).eventually_ne nz
  filter_upwards [ok] with i hi
  rw [R.eq_valid hi]

end JSP1045.Prym.LogChange
#print axioms JSP1045.Prym.LogChange.local_limit
