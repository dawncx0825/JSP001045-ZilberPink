import JSP1045.PrymArcJoint
import JSP1045.PrymFanCanonical
import JSP1045.PrymArcRow

/-! The untwisting at one point is valid in the joint limit of a
continuous square. Use only the test paths that return to the chosen
central point at arbitrarily small positive times. -/
noncomputable section
set_option maxHeartbeats 240000
namespace JSP1045.Prym.Bank
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart Filter _root_.Topology
open scoped unitInterval Matrix.Norms.Elementwise
local notation "η" => algebraMap ℚ ℂ
local notation "tail" => 𝓝[>] (0:I)
variable {S J : Hall} {b : CurveInduction S} {o : Hom J b.Y.H}
    {z : o.ψ b.t = 0} {x : I → J.Pt}
    {n m : Type} [DecidableEq n] [Fintype n] {V : Coeff (H b) n}
    (v : ∀ s, Arc b o z (x s))

def Across : Prop :=
  ∀ f : C(I,I), Approach b (fun i => (v (f i)).lift i) (fun i => (v (f i)).ray.z i)
    (o.pt (x (f 0)))

namespace ImageAt
variable {a : I} {A : Matrix m n ℂ} (R : ImageAt b (o.pt (x a)) V A)

def unit : GL n ℂ := GeneralLinearGroup.map η (R.faces.mark (v a).approach)

theorem joint (h : Across v) :
    Tendsto (fun p : I × I => waveUnit R.N (-(v p.1).ray.z p.2) *
      R.unit v * V.P ((v p.1).lift p.2)) ((𝓝 a) ×ˢ tail) (𝓝 R.C) := by
  apply Fan.joint_test
  intro f e k
  have t := h f
  rw [e] at t
  have u := R.faces.frequent R.nil (v a).approach t (k.mono fun i hi => by rw [hi];exact ⟨rfl,rfl⟩)
  unfold unit
  rw [u]
  exact R.faces.limit t

end ImageAt
end JSP1045.Prym.Bank
#print axioms JSP1045.Prym.Bank.ImageAt.joint
