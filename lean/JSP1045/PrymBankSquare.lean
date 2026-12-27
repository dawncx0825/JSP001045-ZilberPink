import JSP1045.PrymUnitEdge
import JSP1045.PrymChartAxis

/-! The extended edge depends on the face map only. A varying unit in
the normal parameter is absorbed by the extra invertible coordinate. -/
noncomputable section
set_option maxHeartbeats 290000
namespace JSP1045.Prym.Bank
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent FlagGeneration.CurveDetection
open Lattice.Chart
variable {S D U : Hall} {b : CurveInduction S} {e : Edge D.A U.A}

lemma nz (b : CurveInduction S) : b.t ≠ 0 :=
  fun h => b.star.inlet.unit.ne_zero ((congrArg b.star.loc.ψ h).trans (map_zero _))

abbrev space (b : CurveInduction S) := UnitAxis.U b.t

def extended (b : CurveInduction S) (g : Hom D b.Y.H) (z : g.ψ b.t = 0) :
    Edge D.A (space b) :=
  UnitAxis.edge (clear_time b) (nz b) g.ψ z

abbrev wall (b : CurveInduction S) := (UnitAxis.loc b.t).comp (UnitAxis.base b.Y.A)

lemma wall_unit (b : CurveInduction S) : IsUnit (wall b b.t) := by
  have u : IsUnit (UnitAxis.loc b.t (UnitAxis.time b.t)) :=
    IsLocalization.Away.algebraMap_isUnit _
  have v := map_mul (UnitAxis.loc b.t) (UnitAxis.base b.Y.A b.t) (UnitAxis.v b.Y.A)
  exact isUnit_of_mul_isUnit_left (v ▸ u : IsUnit
    (UnitAxis.loc b.t (UnitAxis.base b.Y.A b.t) * UnitAxis.loc b.t (UnitAxis.v b.Y.A)))

private lemma extend_ring {A : Type} [CommRing A] (b : CurveInduction S)
    (f : b.Y.A →+* A) (h : IsUnit (f b.t)) :
    ∃ k : b.star.U.A →+* A, k.comp b.star.loc.ψ = f := by
  let := b.star.loc.ψ.toAlgebra
  have := b.star.inlet.away
  let k := IsLocalization.Away.lift b.t h (S := b.star.U.A)
  exact ⟨k,RingHom.ext fun x => IsLocalization.Away.lift_eq b.t h x⟩

lemma project_exists (b : CurveInduction S) :
    ∃ k : (H b).A →+* space b, k.comp b.star.loc.ψ = wall b :=
  extend_ring b (wall b) (wall_unit b)

def project (b : CurveInduction S) := (project_exists b).choose

lemma project_eq (b : CurveInduction S) : (project b).comp b.star.loc.ψ = wall b :=
  (project_exists b).choose_spec

variable (r : Bank (D := D) (U := U) b e)

lemma origin_zero : r.origin.ψ b.t = 0 := by
  change e.base (r.a b.t) = 0
  simpa only [r.coord,map_mul,r.one,mul_one] using e.zero

def embed : e.Square (extended b r.origin r.origin_zero) :=
  UnitAxis.square (clear_time b) (nz b) r.origin.ψ r.origin_zero r.a r.unit rfl r.one r.coord

lemma project_open : r.embed.openMap.comp (project b) = r.f.ψ := by
  apply b.star.surj
  rw [RingHom.comp_assoc,project_eq,r.op]
  unfold wall
  rw [← RingHom.comp_assoc]
  change (r.embed.openMap.comp (UnitAxis.loc b.t)).comp (UnitAxis.base b.Y.A) = _
  have k : r.embed.openMap.comp (UnitAxis.loc b.t) =
      e.loc.comp (UnitAxis.plug r.a r.unit) := r.embed.onOpen
  rw [k]
  ext x
  exact congrArg e.loc (UnitAxis.read_base r.a r.unit x)

end JSP1045.Prym.Bank
#print axioms JSP1045.Prym.Bank.project_open
