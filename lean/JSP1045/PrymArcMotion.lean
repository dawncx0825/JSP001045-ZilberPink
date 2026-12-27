import JSP1045.PrymArcFamily
import JSP1045.PrymArcContinuous
import JSP1045.PrymArcRope

/-! Lift a family with fixed time-coordinate and compare the rows at
its two ends. No special arithmetic hypothesis along the path. -/
noncomputable section
set_option maxHeartbeats 360000
namespace JSP1045.Prym.Bank
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent FlagGeneration.CurveDetection
open Lattice.Chart Filter _root_.Topology Set
open scoped unitInterval
local notation "η" => algebraMap ℚ ℂ
variable [Current] {S J : Hall} {b : CurveInduction S} {o : Hom J b.Y.H}
    {z : o.ψ b.t = 0} {g : Pass J S} (r : b.x.comp o = g.toHom)
    {n m : Type} [DecidableEq n] [Fintype n] [Fintype m] {V : Coeff (H b) n}
    (p : C(I,J.Mark)) (v : ∀ i, MarkedRay (H b) (basicEdge b o z) (J.loc (p i)).toRingHom)
    (h : (basicEdge b o z).Family (fun i => (v i).ray))
    (q : Continuous (fun i => (v i).lift 1))

include h q in
theorem same_along (V : Coeff (H b) n) (s t : I) :
    V.tr _ _ (basicArc r (x := J.loc (p s)) (v s)).inertia =
      V.tr _ _ (basicArc r (x := J.loc (p t)) (v t)).inertia := by
  erw [basic_inertia,basic_inertia]
  let d : Path s t := ⟨⟨Set.Icc.convexComb s t,Set.Icc.continuous_convexComb _ _⟩,by simp,by simp⟩
  let k : Path (p (d 0)) (p (d 1)) := ⟨⟨_,p.continuous.comp d.continuous⟩,rfl,rfl⟩
  have e : V.tr _ _ (v (d 0)).inertia = V.tr _ _ (v (d 1)).inertia :=
    family_inertia V.toArithmeticSystem k _ (q.comp d.continuous) _ (h.comp d.continuous)
      (fun i => (v (d i)).runs) rfl rfl (v (d 0)).runs (v (d 1)).runs
  rw [d.source,d.target] at e
  exact e

variable {A : J.Mark → Matrix m n ℂ} (R : ∀ s, ImageAt b (o.pt (J.loc s)) V (A s))
    (eq : ∀ s t e, V.P t = GeneralLinearGroup.map η (V.shift s t e) * V.P s)
    (c : Continuous A)

def Neighbors (z : o.ψ b.t = 0) (s t : J.Mark) :=
  ∃ (d : Path s t) (a : Arc b o z (J.loc s)) (u : Arc b o z (J.loc t)),
    (R s).row a = (R t).row u ∧
      V.tr _ _ (a.up u (J.sail ((Path.Homotopic.Quotient.mk d).map J.loc))) = 1

include h q eq c in
theorem motion (a : Across (fun i => basicArc r (x := J.loc (p i)) (v i))) :
    Neighbors R z (p 0) (p 1) := by
  let l : Path (p 0) (p 1) := ⟨p,rfl,rfl⟩
  refine ⟨l,basicArc r (v 0),basicArc r (v 1),?_,?_⟩
  · exact rows_equal eq _ a (fun i => R (p i)) (c.comp p.continuous) (same_along r p v h q V) 0 1
  erw [basic_up]
  exact family_transport V.toArithmeticSystem l _ q _ h (fun i => (v i).runs)
    rfl rfl (v 0).runs (v 1).runs

end JSP1045.Prym.Bank
#print axioms JSP1045.Prym.Bank.motion
