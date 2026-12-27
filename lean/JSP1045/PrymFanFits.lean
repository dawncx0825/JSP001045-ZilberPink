import JSP1045.PrymFanLine

/-! The two coordinates of the chart and the full logarithm determine
the ray in the Laurent extension, including its irrelevant value at zero. -/
noncomputable section
set_option maxHeartbeats 300000
namespace JSP1045.Prym.Fan.Line
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent
open Lattice.Chart Disk Disk.Coordinates Filter _root_.Topology Set Bank
open scoped unitInterval
variable {S J : Hall} {b : CurveInduction S} [Fintype b.ι] {o : Hom J b.Y.H}
    {z : o.ψ b.t = 0} {x : J.Pt} {c : b.Y.A}
    {D : Coordinates b (o.pt x) c} (L : Fan.Line D) (v : Arc b o z x)

lemma origin (hy : o.ψ b.t = 0) :
    L.ray.point 0 = x.toRingHom.comp (extended b o hy).base := by
  have t : o.pt x b.t = 0 := by change x (o.ψ b.t) = 0; rw [hy,map_zero]
  apply UnitAxis.ext
  · intro u
    rw [L.ray_base,L.seat_zero t]
    change x (o.ψ u) = x (UnitAxis.plug o.ψ isUnit_one (UnitAxis.base b.Y.A u))
    rw [UnitAxis.read_base]
  rw [L.ray_v,L.one]
  change Puiseux.q 0 = x (UnitAxis.plug o.ψ isUnit_one (UnitAxis.v b.Y.A))
  rw [UnitAxis.read_v,map_one]
  simp [Puiseux.q]

lemma fits (log : ∀ i, L.u i + L.d i = v.ray.z i)
    (wet_eq : ∀ i, 0 < i → L.seat i = wet b (v.lift i)) : L.ray = v.ray := by
  refine Ray.ext (funext fun i => ?_) (funext log)
  rcases eq_or_lt_of_le (show 0 ≤ i from i.prop.1) with rfl|hi
  · exact (L.origin z).trans v.runs.start.symm
  have e (r : b.Y.A) : L.ray.point i (UnitAxis.base b.Y.A r) =
      v.ray.point i (UnitAxis.base b.Y.A r) := by
    rw [L.ray_base,wet_eq i hi]
    exact (RingHom.congr_fun (v.point i hi) r).symm
  apply UnitAxis.ext e
  have k : L.ray.point i (UnitAxis.time b.t) = v.ray.point i (UnitAxis.time b.t) := by
    rw [L.exp i hi,show L.ray.z i = v.ray.z i from log i]
    exact v.runs.exp i (v.positive i hi).ne_zero
  have n : v.ray.point i (UnitAxis.time b.t) ≠ 0 := (v.positive i hi).ne_zero
  rw [UnitAxis.time,map_mul] at n
  rw [UnitAxis.time,map_mul,map_mul,e] at k
  exact mul_left_cancel₀ (left_ne_zero_of_mul n) k

end JSP1045.Prym.Fan.Line
#print axioms JSP1045.Prym.Fan.Line.fits
