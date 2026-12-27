import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Trace
import JSP1045.PinkGrowthShort

/-! A bounded dilation generator for the short subspace, without a choice of
roots or a maximal polydisc. The projection construction is motivated by
Sernau, Hermitian/Cusp/Positive. -/
noncomputable section
namespace JSP1045.PinkGrowth
open Module Submodule LieAlgebra

variable {E : Type} [LieRing E] [LieAlgebra ℝ E] [FiniteDimensional ℝ E]
  {V : Submodule ℝ E}

def kill (v w : E) : ℝ := LinearMap.trace ℝ E ((ad ℝ E v).comp (ad ℝ E w))

theorem InnerAbelian.isotropic (h : InnerAbelian V) {v w : E} (hv : v ∈ V) (hw : w ∈ V) :
    kill v w = 0 := by
  unfold kill
  apply IsNilpotent.eq_zero
  apply LinearMap.isNilpotent_trace_of_isNilpotent
  refine ⟨2,?_⟩
  apply LinearMap.ext
  intro x
  rw [sq,Module.End.mul_apply]
  simp only [LinearMap.comp_apply,ad_apply,LinearMap.zero_apply,h.1 w hw _ (h.2 v hv w hw x),lie_zero]

structure MetricAt (x : E) (Q : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : Prop where
  sym : ∀ v w, Q v w = Q w v
  pos : ∀ v, v ≠ 0 → 0 < Q v v
  selfAdj : ∀ v u w : E, Q ⁅⁅v,x⁆,u⁆ w = Q u ⁅⁅v,x⁆,w⁆
  hodge : ∀ v w : E, Q ⁅⁅v,x⁆,(-2 : ℝ) • x⁆ w = Q v w + kill v w

variable {x : E} {Q : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}

lemma MetricAt.project (m : MetricAt x Q) (V : Submodule ℝ E) (z : E) :
    ∃ e ∈ V, Q e e ≤ Q z z ∧ ∀ v ∈ V, Q e v = Q z v := by
  let A : V →ₗ[ℝ] Module.Dual ℝ V := Q.domRestrict₁₂ V V
  have inj : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    intro w hw
    by_contra he
    have t : Q w.val w.val = 0 := DFunLike.congr_fun hw w
    exact (m.pos _ (fun e => he (Subtype.ext e))).ne t.symm
  have sur : Function.Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp inj
  obtain ⟨e,he⟩ := sur ((Q z).domRestrict V)
  have eq (v : E) (hv : v ∈ V) : Q e.val v = Q z v := DFunLike.congr_fun he ⟨v,hv⟩
  refine ⟨e.val,e.property,?_,eq⟩
  by_cases h : z - e.val = 0
  · rw [sub_eq_zero.mp h]
  have gt := m.pos _ h
  rw [map_sub Q,LinearMap.sub_apply,map_sub,map_sub,m.sym e.val z,eq _ e.property] at gt
  linarith [eq _ e.property]

lemma InnerAbelian.comm (h : InnerAbelian V) {e v : E} (he : e ∈ V) (hv : v ∈ V) (x : E) :
    ⁅⁅e,x⁆,v⁆ = ⁅⁅v,x⁆,e⁆ := by
  rw [lie_lie, h.1 e he v hv, lie_zero, sub_zero, ← lie_skew, ← neg_lie, lie_skew]

theorem InnerAbelian.direction (h : InnerAbelian V) (m : MetricAt x Q) :
    ∃ e ∈ V, Q e e ≤ 4 * Q x x ∧ ∀ v ∈ V, ⁅⁅e,x⁆,v⁆ = v := by
  obtain ⟨e,he,le,eq⟩ := m.project V ((-2 : ℝ) • x)
  refine ⟨e,he,?_,fun v hv => ?_⟩
  · simp only [map_smul,LinearMap.smul_apply,smul_eq_mul] at le
    linarith
  rw [h.comm he hv]
  have keep (w : E) (hw : w ∈ V) : ⁅⁅v,x⁆,w⁆ ∈ V := by
    rw [← lie_skew]
    exact V.neg_mem (h.2 w hw v hv x)
  have test (w : E) (hw : w ∈ V) : Q ⁅⁅v,x⁆,e⁆ w = Q v w := by
    rw [m.selfAdj,eq _ (keep w hw),← m.selfAdj,m.hodge,h.isotropic hv hw,add_zero]
  by_contra ne
  have hpos := m.pos _ (sub_ne_zero.mpr ne)
  rw [map_sub Q,LinearMap.sub_apply,test _ (V.sub_mem (keep e he) hv),sub_self] at hpos
  exact hpos.false

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.InnerAbelian.direction
