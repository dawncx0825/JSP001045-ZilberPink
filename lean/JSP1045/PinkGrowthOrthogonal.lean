import JSP1045.PinkGrowthCartan
import Mathlib.Analysis.InnerProductSpace.Trace

/-! The twisted trace pairing is an intrinsic positive form, independent of
the auxiliary invariant metric used to see the infinitesimal adjoints. -/
noncomputable section
namespace JSP1045.PinkGrowth
open LieAlgebra Module
open scoped InnerProductSpace

variable {E : Type} [LieRing E] [LieAlgebra ℝ E] [FiniteDimensional ℝ E]

@[instance_reducible] def metricCore (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (s : ∀ u v, B u v = B v u)
    (p : ∀ u, u ≠ 0 → 0 < B u u) : InnerProductSpace.Core ℝ E where
  inner := fun x y => B x y
  conj_inner_symm u v := s v u
  re_inner_nonneg u := by
    change 0 ≤ B u u
    by_cases h : u = 0
    · simp [h]
    exact (p _ h).le
  add_left u v w := by simp
  smul_left u v r := by simp
  definite u h := Classical.byContradiction fun ne => (p _ ne).ne h.symm

abbrev Eucl (E : Type) [LieRing E] [LieAlgebra ℝ E] :=
  EuclideanSpace ℝ (Fin (finrank ℝ E))

lemma realize_metric (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (s : ∀ u v, B u v = B v u)
    (p : ∀ u, u ≠ 0 → 0 < B u u) :
    ∃ J : E ≃ₗ[ℝ] Eucl E, ∀ v w, ⟪J v,J w⟫_ℝ = B v w := by
  let c := metricCore B s p
  let := c.toNormedAddCommGroup
  let := InnerProductSpace.ofCore c.toCore
  let b := stdOrthonormalBasis ℝ E
  exact ⟨b.repr.toLinearEquiv,fun v w => b.repr.inner_map_map v w⟩

lemma cartan_positive (θ : E ≃ₗ⁅ℝ⁆ E)
    (central : ∀ v : E, (∀ w : E, ⁅v,w⁆ = 0) → v = 0)
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (s : ∀ u v, B u v = B v u)
    (p : ∀ u, u ≠ 0 → 0 < B u u)
    (skew : ∀ x u v, B ⁅x,u⁆ v = - B u ⁅θ x,v⁆) :
    ∃ Q : E →ₗ[ℝ] E →ₗ[ℝ] ℝ, (∀ v w, Q v w = -kill (θ v) w) ∧
      (∀ u v, Q u v = Q v u) ∧ (∀ u, u ≠ 0 → 0 < Q u u) := by
  let c := metricCore B s p
  let := c.toNormedAddCommGroup
  let := InnerProductSpace.ofCore c.toCore
  let b := stdOrthonormalBasis ℝ E
  let F (i) := ((-LieAlgebra.ad ℝ E (b i)) : E →ₗ[ℝ] E)
  have e (i) (v) : F i v = ⁅v,b i⁆ := by simp only [F,LinearMap.neg_apply,ad_apply,lie_skew]
  let Q := ∑ i, B.compl₁₂ (F i) (F i)
  have q (v w) : Q v w = ∑ i, B ⁅v,b i⁆ ⁅w,b i⁆ := by
    simp only [Q,LinearMap.sum_apply,LinearMap.compl₁₂_apply,e]
  refine ⟨Q,?_,?_,?_⟩
  · intro v w
    rw [q,kill,LinearMap.trace_eq_sum_inner _ b,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => skew v (b i) ⁅w,b i⁆
  · intro v w
    rw [q,q]
    exact Finset.sum_congr rfl fun _ _ => s _ _
  · intro u ne
    rw [q]
    have h : ∃ i, ⁅u,b i⁆ ≠ 0 := by
      by_contra! he
      apply ne
      apply central u
      intro v
      rw [← b.sum_repr v,lie_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [lie_smul,he i,smul_zero]
    obtain ⟨i,hi⟩ := h
    apply Finset.sum_pos' _ ⟨i,Finset.mem_univ i,p _ hi⟩
    intro j _
    by_cases t : ⁅u,b j⁆ = 0
    · simp [t]
    exact (p _ t).le

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.cartan_positive
#print axioms JSP1045.PinkGrowth.realize_metric
