import JSP1045.PrymUniformAxis
import JSP1045.PrymFanRadial
import JSP1045.PrymDiskPromote

/-! Agreement between the algebraic time displacement and a local
analytic disk lift up to a single rational marking. -/
noncomputable section
set_option maxHeartbeats 320000
namespace JSP1045.Prym.Disk
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Analytic
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Transport
open Lattice.Chart Coordinates Filter _root_.Topology Set Metric
variable {S : Hall} {b : CurveInduction S} [Fintype b.ι] {x : b.Y.Pt}
    {n : Type} [DecidableEq n] [Fintype n] {V : Coeff (H b) n}
    {c : b.Y.A} {D : Coordinates b x c} {a : D.W → ℂ → (H b).Mark}
    {r : ℝ} {p : ℂ → (H b).Mark}
local notation "η" => algebraMap ℚ ℂ

lemma axis_disk (D : Coordinates b x c) (t : x b.t = 0) :
    ∀ᶠ z in 𝓝 (0 : ℂ), axis b x z = D.point D.center z := by
  have d : ∀ᶠ z in 𝓝 (0 : ℂ), domain b x z :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually (domain_near b x)
  have e : ContinuousAt (axis b x) 0 :=
    (axis_cont b d.self_of_nhds).comp (f := fun z : ℂ => (x,z))
      (continuous_const.prodMk continuous_id).continuousAt
  have l := e.tendsto
  rw [axis_zero] at l
  filter_upwards [d,l.eventually D.left] with z hz h
  rw [axis_base b hz,axis_time b hz t] at h
  exact h.symm

theorem match_disk (g : V.Good) (t : x b.t = 0) (ha : D.Lifts a)
    (hr : 0 < r) (cp : ∀ z, ‖Puiseux.q z‖ < r → ContinuousAt p z)
    (ep : ∀ z, ‖Puiseux.q z‖ < r → wet b (p z) = axis b x (Puiseux.q z)) :
    ∃ U : GL n ℚ, ∀ᶠ z in Jacobi.high,
      V.P (a D.center z) = GeneralLinearGroup.map η U * V.P (p z) := by
  obtain ⟨δ,hδ,f⟩ := Metric.eventually_nhds_iff.mp (axis_disk D t)
  let d := min (min r D.δ) δ
  have pos : 0 < d := lt_min (lt_min hr D.pos) hδ
  have := Puiseux.sector_simplyConnected pos
  let E := Puiseux.sector d
  have c₁ : ContinuousOn p E := fun z hz =>
    (cp z (lt_min_iff.mp (lt_min_iff.mp hz).1).1).continuousWithinAt
  have c₂ : ContinuousOn (a D.center) E := fun z hz =>
    (ha.fibre D.center (lt_min_iff.mp (lt_min_iff.mp hz).1).2).1.continuousWithinAt
  let l : C(E,(H b).Mark) := ⟨_,c₁.domRestrict⟩
  let k : C(E,(H b).Mark) := ⟨_,c₂.domRestrict⟩
  have eq (z : E) : (H b).loc (l z) = (H b).loc (k z) := by
    obtain ⟨u,v⟩ := lt_min_iff.mp (show ‖Puiseux.q z.val‖ < d from z.prop)
    apply b.star.openImm.isOpenEmbedding.injective
    change wet b (p z) = b.star.loc.pt ((H b).loc (a D.center z))
    rw [ep _ (lt_min_iff.mp u).1,(ha _ _ (lt_min_iff.mp u).2).2,f (by rwa [dist_zero_right])]
  obtain ⟨s⟩ := (inferInstance : Nonempty E)
  refine ⟨V.shift _ _ (eq s),?_⟩
  filter_upwards [show ∀ᶠ z in Jacobi.high, ‖Puiseux.q z‖ < d from small pos] with z hz
  rw [← V.toArithmeticSystem.shift_eq l k eq ⟨z,hz⟩ s]
  exact g.P_eq _ _ (eq ⟨z,hz⟩)

end JSP1045.Prym.Disk
#print axioms JSP1045.Prym.Disk.match_disk
