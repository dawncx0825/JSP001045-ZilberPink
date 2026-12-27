import JSP1045.PrymLogFan
import JSP1045.PrymUnitCont
import JSP1045.PrymArcCut

/-! A lifted path in the analytic disk with a separate logarithm of
the Laurent coordinate. -/
noncomputable section
set_option maxHeartbeats 265000
namespace JSP1045.Prym.Fan
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent
open Lattice.Chart Disk Disk.Coordinates Filter _root_.Topology Set Bank
open scoped unitInterval
variable {S : Hall} {b : CurveInduction S} [Fintype b.ι] {y : b.Y.Pt} {c : b.Y.A}

structure Line (D : Coordinates b y c) where
  w : C(I,D.W)
  start : w 0 = D.center
  u : I → ℂ
  cu : ContinuousOn u (Ioi 0)
  cv : Continuous (value u)
  small (i : I) : ‖value u i‖ < D.δ
  d : C(I,ℂ)
  one : d 0 = 0

namespace Line
variable {D : Coordinates b y c} (L : Line D)

def seat (i : I) := D.point (L.w i) (value L.u i)

lemma seat_cont : Continuous L.seat := by
  apply continuous_iff_continuousAt.mpr
  intro i
  exact (D.hol _ (L.w i).prop _ (mem_ball_zero_iff.mpr (L.small i))).continuousAt.tendsto.comp
    (((continuous_subtype_val.comp L.w.continuous).prodMk L.cv).tendsto i)

lemma seat_zero (hy : y b.t = 0) : L.seat 0 = y := by
  rw [seat,L.start,show value L.u 0 = 0 from ite_eq_left rfl]
  change D.F (other b y,0) = _
  rw [← hy]
  exact D.left.self_of_nhds

def ray : Ray (UnitAxis.R b.Y.A) where
  point i := UnitAxis.plug (L.seat i).toRingHom (isUnit_iff_ne_zero.mpr (Puiseux.q_ne (L.d i)))
  z i := L.u i + L.d i

lemma ray_base (i : I) (x : b.Y.A) :
    L.ray.point i (UnitAxis.base b.Y.A x) = L.seat i x := UnitAxis.read_base _ (isUnit_iff_ne_zero.mpr (Puiseux.q_ne (L.d i))) x

lemma ray_v (i : I) :
    L.ray.point i (UnitAxis.v b.Y.A) = Puiseux.q (L.d i) := UnitAxis.read_v _ (isUnit_iff_ne_zero.mpr (Puiseux.q_ne (L.d i)))

lemma ray_t (i : I) : L.ray.point i (UnitAxis.time b.t) =
    value L.u i * Puiseux.q (L.d i) := by
  rw [UnitAxis.time,map_mul,L.ray_base,L.ray_v,seat,D.time_eq _ (L.small i)]

lemma exp (i : I) (hi : 0 < i) :
    L.ray.point i (UnitAxis.time b.t) = Puiseux.q (L.ray.z i) := by
  rw [L.ray_t,value_pos _ hi,← Puiseux.q_add]
  rfl

lemma valid (i : I) (h : L.ray.point i (UnitAxis.time b.t) ≠ 0) : 0 < i := by
  rcases eq_or_lt_of_le i.prop.1 with e|e
  · have eq : i = 0 := Subtype.ext e.symm
    exact False.elim (h (by rw [eq,L.ray_t];simp [value]))
  exact e

lemma seat_lift {a : D.W → ℂ → (H b).Mark} (h : D.Lifts a) (i : I) (hi : 0 < i) :
    wet b (a (L.w i) (L.u i)) = L.seat i := by
  have s := L.small i
  rw [value_pos _ hi] at s
  rw [seat,value_pos _ hi]
  exact (h _ _ s).2

end Line
end JSP1045.Prym.Fan
#print axioms JSP1045.Prym.Fan.Line.exp
