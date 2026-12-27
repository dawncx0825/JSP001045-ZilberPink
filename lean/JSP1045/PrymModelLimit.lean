import JSP1045.PrymTailExact

/-! At a point of the central divisor use one rational turn and one
limiting period for all rays. The residue is computed in the given frame. -/
noncomputable section
set_option maxHeartbeats 320000
namespace JSP1045.Prym.Lattice.Chart.Model
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix Groups
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients HodgeMetric Transport
open Filter _root_.Topology Set Disk Disk.Coordinates
open scoped unitInterval
variable {S : Hall} {n : Type} [DecidableEq n] [Fintype n]
    {b : CurveInduction S} {V : Coeff (H b) n} (M : Model b V)

theorem face (good : V.Good) {y : b.Y.Pt} (hy : y b.t = 0) (nz : y M.L.a ≠ 0) :
    ∃ (T : GL n ℚ) (C : GL n ℂ), IsNilpotent (nilLog T) ∧
      θ • (C.val * M.residue y) = logTurn T * C.val ∧
      FaceLimit b y M.localPeriod (logTurn T) C := by
  let := Fintype.ofFinite b.ι
  let D := Classical.choice (coordinates b hy nz)
  obtain ⟨a,ha⟩ := D.lift
  obtain ⟨T,h⟩ := M.patch D ha good
  obtain ⟨C,-,res,f⟩ := h.limit D.center
  obtain ⟨_,nil,-⟩ := (h.ode D.center).extend
  have center : D.point D.center 0 = y := by
    change D.F (other b y,0) = y
    rw [← hy]
    exact D.left.self_of_nhds
  rw [center] at res
  refine ⟨T,C,nil,res,?_⟩
  intro p z k
  obtain ⟨v,t,hv⟩ := k.exact_log hy
  have cp : ∀ᶠ i in 𝓝[>] (0:I), ContinuousAt p i :=
    eventually_nhdsWithin_of_forall (isOpen_Ioi.continuousOn_iff.mp k.cont)
  obtain ⟨x,hx,tv,a'⟩ := D.track ha cp k.lim hy v hv
  obtain ⟨U,u⟩ := align V.toArithmeticSystem a'
  refine ⟨U,?_⟩
  have ok : ∀ᶠ i in 𝓝[>] (0:I), M.Valid (p i) :=
    ((Sol.continuous_apply M.L.a).continuousAt.tendsto.comp k.lim).eventually_ne nz
  apply (retime (f hx tv) t).congr'
  filter_upwards [u,ok] with i ui vi
  obtain ⟨eq,rfl⟩ := ui
  have va : M.Valid (a (x i) (v i)) := by
    have m : (H b).eval (a (x i) (v i)) = (H b).eval (p i) := congrArg Sol.toRingHom eq.symm
    unfold Valid;rw [m];exact vi
  rw [mul_assoc]
  exact congrArg (_ * ·) (Units.ext (M.local_shift good eq vi va))

end JSP1045.Prym.Lattice.Chart.Model
#print axioms JSP1045.Prym.Lattice.Chart.Model.face
