import JSP1045.PinkGrowthDirection

/-! The metric identities for the short-space argument follow from
the weight-zero Cartan involution and the three adjoint weights. -/
noncomputable section
namespace JSP1045.PinkGrowth
open LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {E : Type} [LieRing E] [LieAlgebra ℝ E] [FiniteDimensional ℝ E]

theorem kill_lie (a b c : E) : kill ⁅a,b⁆ c = kill a ⁅b,c⁆ := by
  unfold kill
  rw [← Module.End.mul_eq_comp,← Module.End.mul_eq_comp,LieHom.map_lie,LieHom.map_lie]
  exact LinearMap.trace_lie_mul_eq _ _ _

theorem metricAt_of_cartan (x : E) (θ : E ≃ₗ⁅ℝ⁆ E) (Q : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (inv : ∀ v, θ (θ v) = v) (form : ∀ v w, Q v w = -kill (θ v) w)
    (sym : ∀ v w, Q v w = Q w v) (pos : ∀ v, v ≠ 0 → 0 < Q v v)
    (weight : ∀ v : E, θ v = v + (2:ℝ) • ⁅⁅v,x⁆,x⁆)
    (odd : ∀ v : E, θ ⁅v,x⁆ = -⁅v,x⁆) : MetricAt x Q := by
  refine ⟨sym,pos,?_,?_⟩
  · intro v u w
    rw [form,LieEquiv.map_lie,odd,neg_lie,lie_skew,kill_lie,form]
  · intro v w
    have h : Q (θ v) w = -kill v w := by rw [form,inv]
    rw [weight,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul] at h
    rw [lie_smul,map_smul,LinearMap.smul_apply,smul_eq_mul]
    linarith

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.metricAt_of_cartan
