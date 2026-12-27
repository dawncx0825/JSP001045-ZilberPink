/-
SPDX-License-Identifier: Apache-2.0
The joint analyticity calculation uses the quadratic factor from
OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2,
OAI/NumberTheory/Transcendence/Exponential/Siegel/Observable.lean.
-/
import JSP1045.PinkThetaGrid

/-! Norm of the theta vector in its homology trivialization. -/
noncomputable section
namespace JSP1045.Jacobi
open Matrix OAI.NumberTheory.Transcendence MatrixAnalytic Exponential.Siegel ThetaSpace
open scoped Matrix.Norms.Elementwise
variable {g : ℕ} {τ : Mat g} [BasisBounds.{0}] (G : Grid g)

lemma joint_F (h : IsSiegel τ) (u w : Vect g) :
    AnalyticAt ℂ (Function.uncurry (thetaF u)) (τ,w) := by
  have a := (analyticAt_W τ).comp (analyticAt_fst (p := (τ,w)))
  have b : AnalyticAt ℂ (fun p => fstV p.2) (τ,w) :=
    (analyticAt_pi_iff (f := fun i (p : Mat g × Vect g) => p.2 (Sum.inl i))).mpr
      fun i => analyticAt_snd.pi_apply (Sum.inl i)
  have c := a.matrix_mulVec (analyticAt_snd (p := (τ,w)))
  exact (analyticAt_const.mul (b.dotProduct c)).cexp.mul
    (analyticAt_θ analyticAt_const analyticAt_const analyticAt_fst c h)

lemma F_ne (h : IsSiegel τ) (w : Vect g) : ∃ i : G.I, thetaF i.val.vec τ w ≠ 0 := by
  obtain ⟨i,hi⟩ := grid_nonzero G h (W τ *ᵥ w)
  exact ⟨i,mul_ne_zero (Complex.exp_ne_zero _) hi⟩

abbrev State (g : ℕ) := Mat g × Vect g

def dist0 (x y : State g) : G.I × G.I → ℂ :=
  fun i => thetaF i.1.val.vec x.1 x.2 * thetaF i.2.val.vec y.1 0

def dist1 (x y : State g) : G.I × G.I → ℂ :=
  fun i => thetaF i.2.val.vec y.1 y.2 * thetaF i.1.val.vec x.1 0

lemma dist_pos {x y : State g} (hx : IsSiegel x.1) (hy : IsSiegel y.1) :
    0 < ‖dist0 G x y‖ ∧ 0 < ‖dist1 G x y‖ := by
  obtain ⟨i,hi⟩ := F_ne G hx x.2
  obtain ⟨j,hj⟩ := F_ne G hy 0
  obtain ⟨u,hu⟩ := F_ne G hx 0
  obtain ⟨v,hv⟩ := F_ne G hy y.2
  exact ⟨norm_pos_iff.mpr fun e => mul_ne_zero hi hj (congrFun e (i,j)),
    norm_pos_iff.mpr fun e => mul_ne_zero hv hu (congrFun e (u,v))⟩

def logRatio (x y : State g) := Real.log (‖dist1 G x y‖ / ‖dist0 G x y‖)

theorem logRatio_cont {X : Type} [TopologicalSpace X] {a b : X → State g} {x : X}
    (ca : ContinuousAt a x) (cb : ContinuousAt b x)
    (ha : IsSiegel (a x).1) (hb : IsSiegel (b x).1) :
    ContinuousAt (fun t => logRatio G (a t) (b t)) x := by
  have c0 : ContinuousAt (fun t => dist0 G (a t) (b t)) x := by
    refine continuousAt_pi.mpr fun i => ?_
    exact ((joint_F ha i.1.val.vec (a x).2).continuousAt.comp (f := a) ca).mul
      ((joint_F hb i.2.val.vec 0).continuousAt.comp (f := fun u => ((b u).1, (0 : Vect g))) (cb.fst.prodMk continuousAt_const))
  have c1 : ContinuousAt (fun t => dist1 G (a t) (b t)) x := by
    refine continuousAt_pi.mpr fun i => ?_
    exact ((joint_F hb i.2.val.vec (b x).2).continuousAt.comp (f := b) cb).mul
      ((joint_F ha i.1.val.vec 0).continuousAt.comp (f := fun u => ((a u).1, (0 : Vect g))) (ca.fst.prodMk continuousAt_const))
  obtain ⟨h0,h1⟩ := dist_pos G (x := a x) (y := b x) ha hb
  exact (c1.norm.div c0.norm h0.ne').log (div_pos h1 h0).ne'

end JSP1045.Jacobi
#print axioms JSP1045.Jacobi.logRatio_cont
