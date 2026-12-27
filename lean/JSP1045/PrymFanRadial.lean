import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Tangential.LogAnalysis
import JSP1045.PrymFanEqual
import JSP1045.PrymDivRadialRay

/-! A vertical approach in any disk, together with its translated lift. -/
noncomputable section
set_option maxHeartbeats 220000
namespace JSP1045.Prym.Fan
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent
open Lattice.Chart Disk Disk.Coordinates Filter _root_.Topology Set Bank
open scoped unitInterval
variable {S : Hall} {b : CurveInduction S} [Fintype b.ι] {y : b.Y.Pt} {c : b.Y.A}

theorem vertical (D : Coordinates b y c) :
    ∃ L : Fan.Line D, (∀ i, L.w i = D.center) ∧ (∀ i, L.d i = 0) ∧
      Tendsto L.u (𝓝[>] 0) Coefficients.high := by
  let r := D.δ/2
  have pos : 0 < r := half_pos D.pos
  let z (i : I) := radial ((i:ℝ)*r)
  have val : value z = fun i : I => (((i:ℝ)*r:ℝ):ℂ) := by
    funext i
    rcases eq_or_lt_of_le (show 0 ≤ i from i.prop.1) with e|e
    · rw [← e];simp [value]
    rw [value_pos _ e,radial_eq (mul_pos (show 0 < i.val from e) pos)]
  have cv : Continuous (value z) := by rw [val];fun_prop
  have cu : ContinuousOn z (Ioi 0) := by
    intro i hi
    have p := mul_pos (show 0 < i.val from hi) pos
    have f := (Real.continuousAt_log p.ne').comp (f := fun t : I => (t:ℝ)*r)
      (continuous_subtype_val.mul (continuous_const (y := r))).continuousAt
    exact (Complex.continuous_ofReal.continuousAt.comp f).div_const
      (2 * Real.pi * Complex.I : ℂ) |>.continuousWithinAt
  have small (i : I) : ‖value z i‖ < D.δ := by
    rw [val,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg i.prop.1 pos.le)]
    exact (mul_le_of_le_one_left pos.le i.prop.2).trans_lt (half_lt_self D.pos)
  refine ⟨⟨ContinuousMap.const _ D.center,rfl,z,cu,cv,small,0,rfl⟩,fun _ => rfl,fun _ => rfl,?_⟩
  change Tendsto z _ Jacobi.high
  rw [Jacobi.Stream.high_eq,tendsto_comap_iff]
  have l := cv.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  rw [show value z 0 = 0 from ite_eq_left rfl] at l
  exact l.congr' (eventually_mem_nhdsWithin.mono fun i hi => value_pos _ hi)

def Line.next {D : Coordinates b y c} (L : Fan.Line D) : Fan.Line D :=
  have e : value (fun i => L.u i + 1) = value L.u := by
    funext i
    simp only [value,Puiseux.q_add_one]
  ⟨L.w,L.start,fun i => L.u i + 1,L.cu.add continuousOn_const,by rw [e];exact L.cv,
    by rw [e];exact L.small,L.d,L.one⟩

end JSP1045.Prym.Fan
#print axioms JSP1045.Prym.Fan.vertical
