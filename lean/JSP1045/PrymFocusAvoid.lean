import JSP1045.PrymCenteredCut
import Mathlib.RingTheory.Noetherian.UniqueFactorizationDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-! Simultaneously remove the vanishing orders of a finite collection
of denominators before choosing the central section. -/
noncomputable section
set_option maxHeartbeats 310000
namespace JSP1045.Prym.LogChange
open Matrix OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent Transport
open Lattice.Chart Filter _root_.Topology
variable {S : Hall} {α : Type} [Fintype α] {n : Type} [DecidableEq n] [Fintype n]
    {B : FreeBase (hallChart S) α} {V : Coeff B.star.U.H n}
    (R : Model B.toCurveInduction V) {I : Type} [Fintype I]

theorem avoid (c : B.Centered) (v : B.Y.A) (nv : R.σ v ≠ 0) :
    ∃ (L : LogChange B V R) (j : Hom L.J B.Y.H), L.Focus j ∧ IsUnit (j.ψ v) := by
  obtain ⟨J,u,C,d,op,pt,h,unit,close⟩ := c.2 (R.L.a*v) R.σ R.zero
    (by rw [map_mul]; exact mul_ne_zero R.L.nz nv)
  rw [map_mul,(Commute.all _ _).isUnit_mul_iff] at unit
  obtain ⟨a,s,eq⟩ := h.onStar
  obtain ⟨j,z,x,e⟩ := close.section_at h
  refine ⟨⟨J,u,C,d,a,op,pt,h,s,eq,unit.1⟩,j,⟨x,z,e⟩,?_⟩
  obtain ⟨i,f,g,-⟩ := C.reach 1 one_ne_zero
  have w := e i g
  rw [f] at w
  have t : d.comp i = j := w
  rw [← t]
  exact unit.2.map i.ψ

theorem avoid_all (c : B.Centered) (d : I → B.Y.A) (nd : ∀ i, d i ≠ 0) :
    ∃ (L : LogChange B V R) (j : Hom L.J B.Y.H), L.Focus j ∧
      ∀ i, ∃ (k : ℕ) (a : B.Y.A), d i = B.t^k * a ∧ IsUnit (j.ψ a) := by
  have : IsNoetherianRing B.Y.A := Algebra.FiniteType.isNoetherianRing S.E _
  have t : ¬IsUnit B.t := fun h => (h.map R.σ).ne_zero R.zero
  choose k a good eq using fun i => WfDvdMonoid.max_power_factor' (nd i) t
  obtain ⟨L,j,h,u⟩ := avoid R c (∏ i, a i) (by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ l => good i (R.kernel _ l))
  rw [map_prod] at u
  exact ⟨L,j,h,fun i => ⟨k i,a i,eq i,(IsUnit.prod_iff.mp u) i (Finset.mem_univ _)⟩⟩

end JSP1045.Prym.LogChange
#print axioms JSP1045.Prym.LogChange.avoid_all
