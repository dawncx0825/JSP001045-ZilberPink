import JSP1045.PinkPolarHalf

/-! Lift the explicit affine half-plane. The argument of
PinkGrowth.realLift_hol works on the larger open half-plane. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink.Pink
open OAI.NumberTheory.Transcendence Groups Matrix Analytic Filter Topology
open QGrp Hodge PointedDomain JSP1045.PinkGrowth
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped OAI.NumberTheory.Transcendence.PeriodRelations.ZetaDeterminant
open scoped RealApproximation Matrix.Norms.Operator Satin Plot

variable {m n : PointedDomain}
theorem PolarOrigin.lift_affine (O : PolarOrigin m) {q : m.Hom n}
    (hq : q.φ.RQ) (x : m.dom) {H E : n.P.lie}
    (hH : H ∈ n.D.V) (hE : E ∈ n.D.V) (br : ⁅H,E⁆ = E)
    (y : n.dom) (day : H - Complex.I • E ∈ (n.h y).day) (g : n.moves)
    (e : q.onDom x = g • y) :
    ∃ b : ℂ → m.dom, b 1 = x ∧ (∀ u, O.T (b u) = O.T x) ∧
      ∀ u : ℂ, -1 < u.re → HolAt b u ∧ q.onDom (b u) = realLift hH hE g u • y := by
  have h₁ : realLift hH hE g 1 = g := by
    apply Subtype.ext
    change g.val * realWord H E 1 = g.val
    norm_num [realWord,n.P.ex_zero]
  exact O.lift_half hq x (realLift_hol_open hH hE br y day g) (by simpa only [h₁] using e)

#print axioms PolarOrigin.lift_affine
end JSP1045.PinkBridge
