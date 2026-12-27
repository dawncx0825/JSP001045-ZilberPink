import JSP1045.PrymDivBasicExists
import JSP1045.PrymUniformAxis
import JSP1045.PrymTailChart

/-! A positive shrinking ray taken along the distinguished coordinate
axis of the logarithmic chart. -/
noncomputable section
set_option maxHeartbeats 300000
namespace JSP1045.Prym.Bank
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent FlagGeneration.CurveDetection
open Filter _root_.Topology Lattice.Chart Metric Disk Disk.Coordinates
open scoped unitInterval

variable {S D : Hall} {b : CurveInduction S} [Fintype b.ι]

def Axial {o : Hom D b.Y.H} {z : o.ψ b.t = 0} {x : D.Pt}
    (a : MarkedRay (H b) (basicEdge b o z) x.toRingHom) : Prop :=
  (∀ᶠ i in 𝓝[>] (0:I), wet b (a.lift i) = axis b (o.pt x) (Puiseux.q (a.ray.z i))) ∧
  ∃ r : ℝ, 0 < r ∧ Positive (x := x) a r

theorem axial (o : Hom D b.Y.H) (z : o.ψ b.t = 0) (x : D.Pt) :
    ∃ a : MarkedRay (H b) (basicEdge b o z) x.toRingHom, Axial (b := b) (x := x) a := by
  let y := o.pt x
  have hy : y b.t = 0 := by change x (o.ψ b.t) = 0;rw [z,map_zero]
  have near : ∀ᶠ r : ℝ in 𝓝 0, domain b y (r : ℂ) := by
    have t : Tendsto (fun r : ℝ => (y,(r:ℂ))) (𝓝 0) (𝓝 (y,0)) :=
      (continuous_const.prodMk Complex.continuous_ofReal).tendsto' _ _ (by simp)
    exact t.eventually (domain_near b y)
  obtain ⟨δ,pos,ok⟩ := Metric.mem_nhds_iff.mp near
  let ε := δ / 2
  have ep : 0 < ε := half_pos pos
  let t (i : I) : ℂ := ((i:ℝ)*ε : ℝ)
  have small (i : I) : domain b y (t i) := by
    apply ok
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg i.prop.1 ep.le)]
    exact (mul_le_of_le_one_left ep.le i.prop.2).trans_lt (half_lt_self pos)
  let j (i : I) := axis b y (t i)
  have cj : Continuous j := continuous_iff_continuousAt.mpr fun i =>
    (axis_cont b (small i)).comp (f := fun u => (y,t u)) (by unfold t;fun_prop)
  have base : j 0 = o.pt x := by
    change axis b y ((0:ℝ)*ε : ℝ) = y
    rw [zero_mul,Complex.ofReal_zero,axis_zero]
  have time (i : I) : j i b.t = t i := axis_time b (small i) hy
  obtain ⟨a,hj,hz⟩ := radial_ray o z x ep j cj base time
  refine ⟨a,?_,ε,ep,fun i => ?_,hz⟩
  · filter_upwards [self_mem_nhdsWithin] with i hi
    rw [hz,radial_eq (mul_pos (show 0 < (i:ℝ) from hi) ep)]
    exact Sol.ext (RingHom.congr_fun ((a.loc i hi).symm.trans (hj i)))
  · rw [hj]
    exact time i

end JSP1045.Prym.Bank
#print axioms JSP1045.Prym.Bank.axial
