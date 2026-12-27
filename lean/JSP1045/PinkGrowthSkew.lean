import JSP1045.PinkGrowthAverage

/-! Differentiating invariance under the compact real form. -/
noncomputable section
namespace JSP1045.PinkGrowth
open OAI.AlgebraicGeometry.ZilberPink.Pink
open OAI.NumberTheory.Transcendence Groups Matrix NormedSpace
open QGrp
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Matrix.Norms.Operator

variable {G : QGrp}

lemma deriv_ad (u v : G.lie) (p : G.lie →ₗ[ℝ] ℝ) :
    HasDerivAt (fun t : ℝ => p (G.ad (G.ex (t • u)) v)) (p ⁅u,v⁆) 0 := by
  let i := G.inLie.restrictScalars ℝ
  have k : Function.Injective i := Subtype.val_injective
  obtain ⟨q,hq⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr k)
  let f := (p.comp q).toContinuousLinearMap
  have a (w : G.lie) : f (i w) = p w := congrArg p (DFunLike.congr_fun hq w)
  have e := ((hasDerivAt_exp_smul_const' u.val (0:ℝ)).mul_const v.val).mul
    (hasDerivAt_exp_smul_const (-u.val) (0:ℝ))
  simp only [Pi.mul_def,zero_smul,NormedSpace.exp_zero,one_mul,mul_one,
    mul_neg,← sub_eq_add_neg] at e
  rw [← a ⁅u,v⁆]
  refine (f.hasFDerivAt.comp_hasDerivAt _ e).congr_of_eventuallyEq (.of_forall fun t => ?_)
  dsimp only [Function.comp_def]
  rw [← a]
  change f ((G.ad (G.ex (t • u)) v).val) = f _
  rw [G.ad_val,← G.ex_neg]
  simp only [smul_neg]
  rfl

lemma skew_compact {j : G} {B : G.lie →ₗ[ℝ] G.lie →ₗ[ℝ] ℝ}
    (inv : ∀ g ∈ chill j, ∀ u v, B (G.ad g u) (G.ad g v) = B u v)
    {x : G.lie} (e : mistCc j x = x) (u v : G.lie) :
    B ⁅x,u⁆ v = -B u ⁅x,v⁆ := by
  have a := deriv_ad x u (B.flip v)
  have b := deriv_ad (-x) v (B u)
  have c : (fun t : ℝ => B u (G.ad (G.ex (t • -x)) v)) =
      (fun t : ℝ => B (G.ad (G.ex (t • x)) u) v) := by
    funext t
    have hx : G.ex (t • x) ∈ chill j :=
      (steam_chill j).ex ((RealApproximation.fix (mistCc j)).smul_mem t e)
    rw [← inv _ hx u (G.ad (G.ex (t • -x)) v),smul_neg,G.ex_neg,
      ← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply]
  rw [c,neg_lie,map_neg] at b
  exact a.unique b

lemma twisted_form {j : G} (a : G.Conn) (k : G.Cartan j) (r : j ∈ G.pts ℝ) :
    ∃ W : RealLie G →ₗ[ℝ] RealLie G →ₗ[ℝ] ℝ, (∀ u v, W u v = W v u) ∧
      (∀ u, u ≠ 0 → 0 < W u u) ∧
      ∀ x u v, W ⁅x,u⁆ v = -W u ⁅adR j r x,v⁆ := by
  obtain ⟨B,s,p,inv⟩ := average_form (chill j) k.2
  let i : RealLie G →ₗ[ℝ] G.lie := (RealLie G).toSubmodule.subtype
  let T : RealLie G →ₗ[ℝ] G.lie := Complex.I • i
  let W := B.compl₁₂ i i + B.compl₁₂ T T
  refine ⟨W,fun u v => congrArg₂ (·+·) (s (i u) (i v)) (s (T u) (T v)),?_,?_⟩
  · intro u hu
    have np (w : G.lie) : 0 ≤ B w w := by
      by_cases h : w = 0
      · simp [h]
      exact (p _ h).le
    exact add_pos_of_pos_of_nonneg (p (i u) (fun e => hu (Subtype.ext e))) (np (T u))
  intro x u v
  have ct : RealTwist j := ⟨(G.real_iff).mp r,k.1⟩
  let y := mistCc j x.val
  have e : mistCc j (x.val+y) = x.val+y := by
    unfold y
    rw [map_add,ct.involutive a,add_comm]
  have o : mistCc j (Complex.I • (x.val-y)) = Complex.I • (x.val-y) := by
    unfold y
    rw [map_smulₛₗ,map_sub,ct.involutive a,Complex.conj_I,neg_smul,← smul_neg,neg_sub]
  have b := skew_compact inv e u.val v.val
  have c := skew_compact inv e (Complex.I • u.val) (Complex.I • v.val)
  have d := skew_compact inv o u.val (Complex.I • v.val)
  have f := skew_compact inv o (Complex.I • u.val) v.val
  simp only [add_lie,sub_lie,smul_lie,lie_smul,smul_smul,Complex.I_mul_I,neg_smul,one_smul,
    smul_add,smul_sub,map_add,map_sub,map_neg,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.neg_apply] at b c d f
  have eq : (adR j r x).val = y := by
    change G.ad j x.val = G.ad j (G.lieCc x.val)
    rw [show G.lieCc x.val = x.val from x.property]
  change B ⁅x.val,u.val⁆ v.val + B (Complex.I • ⁅x.val,u.val⁆) (Complex.I • v.val) =
    -(B u.val ⁅(adR j r x).val,v.val⁆ + B (Complex.I • u.val) (Complex.I • ⁅(adR j r x).val,v.val⁆))
  rw [eq]
  linarith

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.twisted_form
