import JSP1045.PrymClockAlong
import JSP1045.PrymTailExact

/-! The normalized clock has the same limiting matrix at every face
point. Its fixed Tate row is retained together with its rational turn. -/
noncomputable section
set_option maxHeartbeats 290000
namespace JSP1045.Prym.MarkedSmoothing
open AlgebraicGeometry CategoryTheory SFT Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients FlagGeneration.LogLattice HodgeMetric
open Filter _root_.Topology Set LegendreFamily Lattice.Chart Disk.Coordinates
open scoped unitInterval
local notation "η" => algebraMap ℚ ℂ
local notation "tail" => 𝓝[>] (0:I)
variable {K : Hall} {X : SNC K.A} {ι : Type}
    {w : ι → (base (Sp K.A) ⟶ X.U)} {N : ℕ} (Z : MarkedSmoothing X w N)

theorem clock_limit (h : Cusp.Normalized Z.ell) :
    ∃ (T : GL Ix ℚ) (C : GL Ix ℂ) (β : Matrix Unit Ix ℚ),
      let R := (GeneralLinearGroup.map η T).val - 1
      R ≠ 0 ∧ R^2 = 0 ∧ β.map η * R = 0 ∧ β.map η * C.val = tatePeriod • Cusp.row ∧
      ∀ y : Z.C.Y.Pt, y Z.C.t = 0 → FaceLimit Z.C.toCurveInduction y (Z.ell.pull Z.leg).P R C := by
  obtain ⟨a,T,C,G,β,ma,ea,d,hb,hw⟩ := h
  obtain ⟨r,m,er⟩ := ma.period.exists
  refine ⟨Z.ell.shift _ _ m,C,β,?_⟩
  rw [er]
  refine ⟨sub_ne_zero.mpr d.nontrivial,d.nil,hb,hw,?_⟩
  intro y hy p z k
  obtain ⟨u,t,cu⟩ := k.exact_log hy
  have cp : ∀ᶠ i in tail, ContinuousAt p i :=
    eventually_nhdsWithin_of_forall (isOpen_Ioi.continuousOn_iff.mp k.cont)
  let s := Z.leg.lift ∘ p
  have eq (i : I) : coord (s i) = wet Z.C.toCurveInduction (p i) Z.C.t := by
    simp only [s,Function.comp_apply,coord,Z.leg.eval_lift,RingHom.comp_apply,Z.pull]
    rfl
  have hu : Tendsto u tail Coefficients.high := by
    change Tendsto u _ Jacobi.high
    rw [Jacobi.Stream.high_eq,tendsto_comap_iff]
    have l := ((Sol.continuous_apply Z.C.t).tendsto y).comp k.lim
    rw [hy] at l
    exact l.congr' (cu.mono fun _ e => e.2.symm)
  obtain ⟨U,e⟩ := Disk.align Z.ell.toArithmeticSystem (s := s) (t := a ∘ u) (by
    filter_upwards [cp,cu,hu.eventually ma.cont,hu.eventually ea] with i pi vi ai ei
    refine ⟨Z.leg.lift.continuous.continuousAt.comp pi,ai.comp vi.1,loc_of_eq ?_⟩
    exact (eq i).trans (vi.2.symm.trans ((q_eq_exp _).symm.trans ei.symm)))
  refine ⟨U,(retime (P := (Z.ell.P ∘ a) ∘ u) (d.untwist.comp hu) t).congr' ?_⟩
  filter_upwards [e] with i ei
  obtain ⟨l,rfl⟩ := ei
  rw [mul_assoc]
  exact congrArg (_ * ·) (Z.spec.good.P_eq _ _ l)

end JSP1045.Prym.MarkedSmoothing
#print axioms JSP1045.Prym.MarkedSmoothing.clock_limit
