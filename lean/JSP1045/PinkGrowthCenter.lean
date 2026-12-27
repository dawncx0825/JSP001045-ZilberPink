import JSP1045.PinkGrowthReal

/-! Centerlessness and invariance of the trace form on the real Lie algebra. -/
noncomputable section
namespace JSP1045.PinkGrowth
open OAI.AlgebraicGeometry.ZilberPink.Pink
open OAI.NumberTheory.Transcendence Groups Matrix NormedSpace
open QGrp LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Matrix.Norms.Operator

lemma kill_conj {E : Type} [LieRing E] [LieAlgebra ℝ E] [FiniteDimensional ℝ E]
    (g : E ≃ₗ⁅ℝ⁆ E) (x y : E) : kill (g x) (g y) = kill x y := by
  have e : (ad ℝ E (g x)).comp (ad ℝ E (g y)) =
      g.toLinearEquiv.conj ((ad ℝ E x).comp (ad ℝ E y)) := by
    ext v
    change ⁅g x,⁅g y,v⁆⁆ = g ⁅x,⁅y,g.symm v⁆⁆
    rw [LieEquiv.map_lie,LieEquiv.map_lie,g.apply_symm_apply]
  unfold kill
  rw [e,LinearMap.trace_conj']

variable {G : QGrp}

lemma adReal_zero (a : G.Conn) (c : G.Centerless)
    (x : RealLie G) (h : ∀ y : RealLie G, ⁅x,y⁆ = 0) : x = 0 := by
  have b (v : G.lie) : ⁅x.val,v⁆ = 0 := by
    have m : v ∈ Submodule.span ℂ (SetLike.coe G.clear) := by rw [G.span_clear]; trivial
    induction m using Submodule.span_induction with
    | mem y hy => exact congrArg Subtype.val (h ⟨y,hy⟩)
    | zero => exact lie_zero _
    | add y z _ _ iy iz => rw [lie_add,iy,iz,add_zero]
    | smul t y _ iy => rw [lie_smul,iy,smul_zero]
  have e : (fun t : ℝ => exp (t • x.val.val)) = fun _ => (1 : G.Mat) := by
    funext t
    have d : G.ex (t • x.val) ∈ Subgroup.center G := by
      rw [center_iff a]
      intro v
      have s : Commute x.val.val v.val := sub_eq_zero.mp (congrArg Subtype.val (b v))
      apply Subtype.ext
      rw [G.ad_val]
      change exp (t • x.val.val) * v.val * _ = _
      rw [(s.smul_left t).exp_left.eq,mul_assoc]
      change v.val * (G.mat (G.ex (t • x.val)) * G.mat (G.ex (t • x.val))⁻¹) = _
      rw [← G.mat_mul,mul_inv_cancel,G.mat_one,mul_one]
    exact (congrArg G.mat (Subgroup.mem_bot.mp (c.le d))).trans G.mat_one
  have a' := hasDerivAt_exp_smul_const x.val.val (0:ℝ)
  erw [e,zero_smul,NormedSpace.exp_zero,one_mul] at a'
  exact Subtype.ext (Subtype.ext (a'.unique (hasDerivAt_const _ _)))

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.adReal_zero
