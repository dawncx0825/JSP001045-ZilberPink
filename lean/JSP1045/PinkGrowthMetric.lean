import JSP1045.PinkGrowthHodge
import JSP1045.PinkGrowthCenter
import JSP1045.PinkGrowthOrthogonal
import JSP1045.PinkGrowthSkew

/-! The intrinsic Euclidean metric at a pure adjoint Hodge point. -/
noncomputable section
namespace JSP1045.PinkGrowth
open OAI.AlgebraicGeometry.ZilberPink.Pink
open OAI.NumberTheory.Transcendence Groups Matrix
open QGrp Hodge
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Matrix.Norms.Operator InnerProductSpace

variable {G : QGrp}

structure AtHodge (h : Hodge G) where
  x : RealLie G
  θ : RealLie G ≃ₗ⁅ℝ⁆ RealLie G
  invol : ∀ v, θ (θ v) = v
  J : RealLie G ≃ₗ[ℝ] Eucl (RealLie G)
  Q : RealLie G →ₗ[ℝ] RealLie G →ₗ[ℝ] ℝ
  metric : MetricAt x Q
  inner : ∀ v w, ⟪J v,J w⟫_ℝ = Q v w
  twist : ∀ v w, Q v w = -kill (θ v) w
  day : ∀ v : G.lie, ⁅v,x.val⁆ - Complex.I • v ∈ h.day

theorem metric_of_weights {h : Hodge G} (a : h.PureWeights)
    (centerless : G.Centerless) (cartan : G.Cartan (h iDel)) : Nonempty (AtHodge h) := by
  have r := (G.real_iff).mpr a.real_i
  let θ := adR (h iDel) r
  obtain ⟨x,d,w,o⟩ := weight_id a
  have inv (v : RealLie G) : θ (θ v) = v := by
    apply Subtype.ext
    change G.ad (h iDel) (G.ad (h iDel) v.val) = v.val
    rw [← Module.End.mul_apply,← map_mul]
    exact (center_iff a.conn _).mp a.sq_i _
  obtain ⟨B,s,p,t⟩ := twisted_form a.conn cartan r
  obtain ⟨Q,e,qs,qp⟩ := cartan_positive θ (adReal_zero a.conn centerless) B s p t
  obtain ⟨J,j⟩ := realize_metric Q qs qp
  refine ⟨⟨x,θ,inv,J,Q,metricAt_of_cartan x θ Q inv e qs qp ?_ ?_,j,e,d⟩⟩
  · intro v
    apply Subtype.ext
    change G.ad (h iDel) v.val = v.val + (2:ℝ) • ⁅⁅v.val,x.val⁆,x.val⁆
    rw [w,← Complex.coe_smul]
    rw [Complex.ofReal_ofNat]
  · exact fun v => Subtype.ext (o v.val)

theorem pure_metric {h : Hodge G} (a : h.PureSeed) : Nonempty (AtHodge h) :=
  metric_of_weights a.silver a.centerless a.cartan

namespace AtHodge

variable {h : Hodge G} (A : AtHodge h)

lemma square (v) : A.Q v v = ‖A.J v‖^2 := by rw [← A.inner,real_inner_self_eq_norm_sq]

lemma preserved (v w) : A.Q (A.θ v) (A.θ w) = A.Q v w := by
  rw [A.twist,A.twist,kill_conj]

def reflection : Eucl (RealLie G) ≃ₗᵢ[ℝ] Eucl (RealLie G) where
  toLinearEquiv := A.J.symm.trans (A.θ.toLinearEquiv.trans A.J)
  norm_map' v := by
    obtain ⟨v,rfl⟩ := A.J.surjective v
    change ‖A.J (A.θ (A.J.symm (A.J v)))‖ = ‖A.J v‖
    rw [A.J.symm_apply_apply]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by rw [← A.square,← A.square,A.preserved])

lemma gram (g : RealLie G ≃ₗ⁅ℝ⁆ RealLie G) (v w) :
    ⟪A.reflection (A.J (g v)),A.J (g w)⟫_ℝ = -kill v w := by
  change ⟪A.J (A.θ (A.J.symm (A.J (g v)))),A.J (g w)⟫_ℝ = _
  rw [A.J.symm_apply_apply,A.inner,A.twist,A.invol,kill_conj]

end AtHodge
end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.pure_metric
#print axioms JSP1045.PinkGrowth.AtHodge.gram
