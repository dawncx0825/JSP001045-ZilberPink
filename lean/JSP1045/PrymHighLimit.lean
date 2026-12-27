import JSP1045.PrymHighTest
import JSP1045.PrymDiskPromote

/-! A full half-plane limit in a fixed disk lift, with the SAME
rational marking as on a single radial path. -/
noncomputable section
set_option maxHeartbeats 340000
namespace JSP1045.Prym.FaceLimit
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart Disk Disk.Coordinates Filter _root_.Topology Set Bank Fan
open scoped unitInterval
variable {S : Hall} {b : CurveInduction S} {y : b.Y.Pt} [Fintype b.ι]
    {c : b.Y.A} {D : Coordinates b y c} (L : Fan.Line D)
    {a : D.W → ℂ → (H b).Mark}
    {n : Type} [DecidableEq n] [Fintype n]
    {P : (H b).Mark → GL n ℂ} {N : Matrix n n ℂ} {C : GL n ℂ}
    (h : FaceLimit b y P N C) (nil : IsNilpotent N)
local notation "η" => algebraMap ℚ ℂ

include nil in
theorem half_plane (ha : D.Lifts a) (hy : y b.t = 0) :
    Tendsto (fun z => waveUnit N (-z) * GeneralLinearGroup.map η (h.mark (L.canonical ha hy)) *
      P (a D.center z)) Jacobi.high (𝓝 C) := by
  intro U hu
  by_contra bad
  obtain ⟨r,small'⟩ := Jacobi.high_iff.mp (show ∀ᶠ z in Jacobi.high, ‖Puiseux.q z‖ < D.δ from
    Disk.small D.pos)
  obtain ⟨z,cz,l,g,q⟩ := Fan.detect (P := fun z => waveUnit N (-z) *
    GeneralLinearGroup.map η (h.mark (L.canonical ha hy)) * P (a D.center z) ∈ U) bad r
  have cv : Continuous (value z) := by
    apply value_cont cz
    rw [Jacobi.Stream.high_eq,tendsto_comap_iff] at l
    exact l
  have sm (i : I) : ‖value z i‖ < D.δ := by
    rcases eq_or_lt_of_le (show 0 ≤ i from i.prop.1) with rfl|hi
    · simpa [value] using D.pos
    rw [value_pos _ hi]
    exact small' _ (g i hi)
  let K : Fan.Line D := ⟨ContinuousMap.const _ D.center,rfl,z,cz,cv,sm,0,rfl⟩
  have t := h.limit (K.canonical ha hy)
  rw [K.mark_eq L h nil ha hy] at t
  apply q
  filter_upwards [t hu] with i hi
  change waveUnit N (-(z i + 0)) * _ * P (a D.center (z i)) ∈ U at hi
  rw [add_zero] at hi
  exact not_not_intro hi

end JSP1045.Prym.FaceLimit
#print axioms JSP1045.Prym.FaceLimit.half_plane
