import JSP1045.PrymGraphCarry
import JSP1045.PrymGraphSquare

/-! Arithmetic data sufficient for the image of the subquotient graph.
The condition persists on every pointed principal chart. -/
noncomputable section
set_option maxHeartbeats 350000
namespace JSP1045.Prym.Graph
open Matrix OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent FlagGeneration.CurveDetection
open Lattice.Chart Bank Cusp HallTile
local notation "K" => ℚ_[2]
variable [Current] {S J T U W : Hall} {n l : Type} [Fintype n] [DecidableEq n] [Fintype l] [DecidableEq l]
    {b : CurveInduction S} {o : Hom J b.Y.H} {z : o.ψ b.t = 0}
    {f : Pass T J} {o' : Hom T b.Y.H}
    (a : MarkedRay (H b) (basicEdge b o z) (J.loc J.zero).toRingHom)
    (V : Coeff (H b) n) (P : ArithmeticSystem 2 J l)
    (G : (n → K) → (l → K) → Prop)

def Acts {W : Hall} (d : Pass W J) (pd : d.Pointed) : Prop :=
  ∀ (q : W.Anchor) x y, G x y →
    G ((V.tr _ _ (a.up a (Ray.based d pd q))).val *ᵥ x)
      ((P.tr J.zero J.zero (Ray.based d pd q)).val *ᵥ y)

def Supported : Prop :=
  (∀ x y, G x y → ∀ t : K, G (x + t • (logMat V a *ᵥ x)) y) ∧
  ∃ (W : Hall) (d : Pass W J) (pd : d.Pointed), d.ψ.Etale ∧ d.ψ.Finite ∧
    Function.Surjective d.lift ∧ Acts a V P G d pd

theorem refine_action [GeometricPeriods.Tin] (s : Supported a V P G)
    (pf : f.Pointed) (op : f.Principal) (e : o' = o.comp f.toHom) (z' : o'.ψ b.t = 0) :
    let v := carry a pf e z'
    (∀ x y, G x y → ∀ t : K, G (x + t • (logMat V v *ᵥ x)) y) ∧
    ∃ (U : Hall) (g : Pass U T) (pg : g.Pointed), DenseFinite g ∧ g.ψ.Etale ∧
      Acts v V (P.pull f) G g pg := by
  obtain ⟨sh,W,d,pd,et,fin,sur,act⟩ := s
  obtain ⟨U,g,p,pg,pp,eq,dg,eg⟩ := square pf op pd et fin sur
  refine ⟨?_,U,g,pg,dg,eg,?_⟩
  · unfold logMat at *
    rw [← carry_inertia a pf e]
    exact sh
  intro q x y h
  have r := act (Ray.based p pp q) x y h
  rw [← based_comp pd pp,based_eq _ (pf.comp pg) eq.symm, based_comp pf pg,
    carry_up a pf e (z' := z')] at r
  erw [tr_based P f pf (Ray.based g pg q)] at r
  exact r

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.refine_action
