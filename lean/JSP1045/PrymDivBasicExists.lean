import JSP1045.PrymDivRadialRay

/-! Every point of the ordinary face admits a positive real radial arc. -/
noncomputable section
namespace JSP1045.Prym.Bank
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent FlagGeneration.CurveDetection
open Filter _root_.Topology Lattice.Chart Metric
open scoped unitInterval

variable {S D : Hall} {b : CurveInduction S}
def Positive {U : Hall} {e : Edge D.A U.A} {x : D.Pt}
    (a : MarkedRay U e x.toRingHom) (ε : ℝ) : Prop :=
  (∀ i : I, a.ray.point i e.t = ((i:ℝ)*ε : ℝ)) ∧
  (∀ i : I, a.ray.z i = radial ((i:ℝ)*ε))

theorem basic_radial (o : Hom D b.Y.H) (z : o.ψ b.t = 0) (x : D.Pt) :
    ∃ R : ℝ, 0 < R ∧ ∀ ε : ℝ, 0 < ε → ε ≤ R →
    ∃ a : MarkedRay (H b) (basicEdge b o z) x.toRingHom, Positive a ε := by
  classical
  letI := Fintype.ofFinite b.ι
  let y := o.pt x
  have h : y b.t = 0 := by change x (o.ψ b.t) = 0;rw [z,map_zero]
  obtain ⟨d⟩ := Disk.coordinates b h (c := 1) (by simp)
  refine ⟨d.δ / 2,half_pos d.pos,fun ε pos hε => ?_⟩
  let t (i : I) : ℂ := ((i:ℝ)*ε : ℝ)
  have small (i : I) : t i ∈ ball (0:ℂ) d.δ := by
    rw [mem_ball_zero_iff]
    unfold t
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg i.prop.1 pos.le)]
    exact (mul_le_of_le_one_left pos.le i.prop.2).trans_lt (hε.trans_lt (half_lt_self d.pos))
  let j (i : I) := d.F (Disk.other b y,t i)
  have cj : Continuous j := continuous_iff_continuousAt.mpr fun i =>
    (d.hol _ (mem_ball_self d.pos) _ (small i)).continuousAt.comp
      (f := fun i : I => (Disk.other b y,t i)) (by unfold t;fun_prop)
  have base : j 0 = o.pt x := by
    have u := d.left.self_of_nhds
    rw [h] at u
    change d.F (Disk.other b y,((0:ℝ)*ε : ℝ)) = y
    rw [zero_mul,Complex.ofReal_zero]
    exact u
  have time (i : I) : j i b.t = t i := d.time _ (mem_ball_self d.pos) _ (small i)
  obtain ⟨a,hj,hz⟩ := radial_ray o z x pos j cj base time
  refine ⟨a,fun i => ?_,hz⟩
  rw [hj]
  exact time i

theorem basic_exists (o : Hom D b.Y.H) (z : o.ψ b.t = 0) (x : D.Pt) :
    Nonempty (MarkedRay (H b) (basicEdge b o z) x.toRingHom) := by
  obtain ⟨R,pos,e⟩ := basic_radial o z x
  exact ⟨(e R pos le_rfl).choose⟩

end JSP1045.Prym.Bank
#print axioms JSP1045.Prym.Bank.basic_exists
