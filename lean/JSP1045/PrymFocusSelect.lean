import JSP1045.PrymFocusAvoid
import JSP1045.PrymAxisFraction

/-! A fixed regular value for each finite quotient, compatible with
every further pass. Only convergent quotients are specialized. -/
noncomputable section
set_option maxHeartbeats 310000
namespace JSP1045.Prym.LogChange
open Matrix OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent Transport
open Lattice.Chart Filter _root_.Topology Disk
variable {S : Hall} {α : Type} [Fintype α] {n : Type} [DecidableEq n] [Fintype n]
    {B : FreeBase (hallChart S) α} {V : Coeff B.star.U.H n}
    (R : Model B.toCurveInduction V) {I : Type} [Fintype I]

theorem select [Fintype B.ι] (c : B.Centered) (d : I → B.Y.A) (nd : ∀ i, d i ≠ 0) :
    ∃ (L : LogChange B V R) (j : Hom L.J B.Y.H), L.Focus j ∧
      ∀ (i : I) (u : B.Y.A), ∃ r : L.J.A, ∀ x : L.J.Pt,
        (∀ᶠ w : ℂ in 𝓝[≠] 0, axis B.toCurveInduction (j.pt x) w (d i) ≠ 0) ∧
        ∀ q : ℂ, Tendsto (fun w => axis B.toCurveInduction (j.pt x) w u /
          axis B.toCurveInduction (j.pt x) w (d i)) (𝓝[≠] 0) (𝓝 q) → x r = q := by
  obtain ⟨L,j,h,v⟩ := avoid_all R c d nd
  refine ⟨L,j,h,fun i u => ?_⟩
  obtain ⟨k,a,e,un⟩ := v i
  refine ⟨j.ψ (coefficient B.toCurveInduction k u) * un.unit⁻¹.val,fun x => ?_⟩
  rw [e]
  obtain ⟨non,l⟩ := fraction_unit (b := B.toCurveInduction) (o := j) h.2.1 u k a x
    (un.map x.toRingHom).ne_zero
  refine ⟨non,fun q hq => ?_⟩
  have inv : x un.unit⁻¹.val = (x (j.ψ a))⁻¹ := by
    change (Units.map x.toRingHom.toMonoidHom un.unit⁻¹).val = _
    rw [map_inv,Units.val_inv_eq_inv_val]
    rfl
  rw [map_mul,inv,← div_eq_mul_inv]
  exact l q hq

end JSP1045.Prym.LogChange
#print axioms JSP1045.Prym.LogChange.select
