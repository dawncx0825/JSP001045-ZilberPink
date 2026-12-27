import JSP1045.PinkPureCusp
import JSP1045.PinkPureOne

/-! Finite flags supporting a nonnegative sum of axial translations.
Repeated occurrences of the same space are absorbed by closure under addition. -/
noncomputable section
namespace JSP1045.PinkGrowth
open OAI.AlgebraicGeometry.ZilberPink Pink
open OAI.NumberTheory.Transcendence Groups Matrix Set Module
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Matrix.Norms.Operator

section
variable {E : Type} [LieRing E] [LieAlgebra ℝ E] [FiniteDimensional ℝ E]
  {L : Set E} {p : E → ℝ} {C u : ℝ} {V : Submodule ℝ E} {x z : E}

def Generated (x z : E) (T : Finset (Submodule ℝ E)) :=
  ∀ M : Set E, 0 ∈ M → (∀ a ∈ M, ∀ b ∈ M, a + b ∈ M) →
    (∀ r : ℝ, 0 ≤ r → ∀ a ∈ M, r • a ∈ M) →
    (∀ i : ↥T, ∀ e, Axis x e i.val → e ∈ M) → z ∈ M

theorem Stack.flag (s : Stack L p C u x V z) :
    ∃ T : Finset (Submodule ℝ E),
      (∀ i ∈ T, i ≤ V ∧ Narrow L p C u i ∧ InnerAbelian i ∧ i ≠ ⊥) ∧
      (∀ i ∈ T, ∀ j ∈ T, i ≤ j ∨ j ≤ i) ∧ Generated x z T := by
  classical
  induction s with
  | empty => exact ⟨∅,by simp,by simp,fun _ h _ _ _ => h⟩
  | @add U W v e r prev le small axis pos ih =>
    obtain ⟨T,t,chain,gen⟩ := ih
    by_cases hn : W = ⊥
    · have he : e = 0 := by simpa [hn] using axis.mem
      rw [he,smul_zero,add_zero]
      exact ⟨T,fun i hi => ⟨(t i hi).1.trans le,(t i hi).2⟩,chain,gen⟩
    refine ⟨insert W T,?_,?_,?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl|h
      · exact ⟨le_rfl,small,axis.inner,hn⟩
      exact ⟨(t i h).1.trans le,(t i h).2⟩
    · intro i hi j hj
      rcases Finset.mem_insert.mp hi with rfl|a <;>
        rcases Finset.mem_insert.mp hj with rfl|b
      · exact .inl le_rfl
      · exact .inr ((t j b).1.trans le)
      · exact .inl ((t i a).1.trans le)
      exact chain _ a _ b
    intro M h add sm ax
    exact add _ (gen M h add sm (fun i => ax ⟨i.val,Finset.mem_insert_of_mem i.property⟩))
      _ (sm _ pos _ (ax ⟨W,Finset.mem_insert_self ..⟩ e axis))
end

variable {G : QGrp} {ι : Type} [Fintype ι] {h : Hodge G}

theorem finite_stacks (A : AtHodge h) (b : LieFrame G ι) {K : Set (G.pts ℝ)}
    (k : IsCompact K) {C u : ℝ} (hc : 1 ≤ C) (hu : 0 < u) :
    ∃ U : Finset (Submodule ℝ (RealLie G)), ∀ g ∈ K, ∀ V z,
      Stack (b.grid : Set (RealLie G)) (weight A g) C u (place A g) V z →
      ∃ T : Finset (Submodule ℝ (RealLie G)), T ⊆ U ∧
        (∀ i j : ↥T, i.val ≤ j.val ∨ j.val ≤ i.val) ∧
        (∀ i : ↥T, InnerAbelian i.val) ∧ (∀ i : ↥T, i.val ≠ ⊥) ∧
        (∀ i : ↥T, i.val ≤ Submodule.span ℝ ((i.val : Set _) ∩ (b.grid : Set _))) ∧
        ∀ M : Set (RealLie G), 0 ∈ M → (∀ a ∈ M, ∀ d ∈ M, a + d ∈ M) →
          (∀ r : ℝ, 0 ≤ r → ∀ a ∈ M, r • a ∈ M) →
          (∀ i : ↥T, ∀ e, Axis (place A g) e i.val → e ∈ M) → z ∈ M := by
  classical
  let f := finite_axes A b k hc hu
  refine ⟨f.toFinset,fun g hg V z s => ?_⟩
  obtain ⟨T,t,c,a⟩ := s.flag
  refine ⟨T,fun i hi => f.mem_toFinset.mpr ⟨g,hg,(t i hi).2.1⟩,
    fun i j => c _ i.property _ j.property,fun i => (t _ i.property).2.2.1,
    fun i => (t _ i.property).2.2.2,fun i => ?_,a⟩
  exact le_trans (t _ i.property).2.1 (Submodule.span_mono (fun _ h => ⟨h.1.2,h.1.1⟩))

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.finite_stacks
