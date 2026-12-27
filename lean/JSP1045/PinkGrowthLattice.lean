import JSP1045.PinkGrowthIntegral
import JSP1045.PinkGrowthMetric
import JSP1045.PinkGrowthDual
import Mathlib.Algebra.Module.ZLattice.Basic

/-! A fixed integral Lie lattice and a single dual denominator for its entire
orbit under the adjoint group. -/
noncomputable section
namespace JSP1045.PinkGrowth
open Set Matrix OAI.AlgebraicGeometry.ZilberPink.Pink
open OAI.NumberTheory.Transcendence Groups Module LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped InnerProductSpace

variable {G : QGrp} {ι : Type} [Fintype ι]

namespace LieFrame
variable (b : LieFrame G ι)

def grid := Submodule.span ℤ (range b.e)

lemma point (i) : b.e i ∈ b.grid := Submodule.subset_span (Set.mem_range_self _)

lemma bracket_grid {v w} (hv : v ∈ b.grid) (hw : w ∈ b.grid) : ⁅v,w⁆ ∈ b.grid := by
  induction hv using Submodule.span_induction with
  | zero => rw [zero_lie]; exact zero_mem _
  | add v w _ _ a c => rw [add_lie]; exact add_mem a c
  | smul t v _ a => rw [smul_lie]; exact b.grid.smul_mem _ a
  | mem v hv =>
    obtain ⟨i,rfl⟩ := hv
    induction hw using Submodule.span_induction with
    | zero => rw [lie_zero]; exact zero_mem _
    | add v w _ _ a c => rw [lie_add]; exact add_mem a c
    | smul t v _ a => rw [lie_smul]; exact b.grid.smul_mem _ a
    | mem w hw =>
      obtain ⟨j,rfl⟩ := hw
      apply (b.e.mem_span_iff_repr_mem ℤ _).mpr
      intro k
      obtain ⟨z,hz⟩ := b.bracket i j k
      exact ⟨z,hz.symm⟩

lemma kill_grid (i j) : ∃ z : ℤ, -kill (b.e j) (b.e i) = z := by
  classical
  have e (k) := (b.e.mem_span_iff_repr_mem ℤ _).mp
    (b.bracket_grid (b.point j) (b.bracket_grid (b.point i) (b.point k))) k
  choose z hz using e
  refine ⟨-∑ k, z k,?_⟩
  rw [Int.cast_neg,Int.cast_sum,kill,LinearMap.trace_eq_matrix_trace ℝ b.e]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  exact (hz k).symm

variable {h : Hodge G} (A : AtHodge h)
abbrev Move (G : QGrp) := RealLie G ≃ₗ⁅ℝ⁆ RealLie G

def moved (g : Move G) :=
  Submodule.span ℤ (range (b.e.map (g.toLinearEquiv.trans A.J)))

lemma mem_moved (g : Move G) (v : RealLie G) :
    A.J (g v) ∈ b.moved A g ↔ v ∈ b.grid := by
  rw [moved,grid,Basis.mem_span_iff_repr_mem,Basis.mem_span_iff_repr_mem]
  have e : (b.e.map (g.toLinearEquiv.trans A.J)).repr (A.J (g v)) = b.e.repr v := by
    change b.e.repr (g.symm (A.J.symm (A.J (g v)))) = _
    rw [A.J.symm_apply_apply,g.symm_apply_apply]
  rw [e]

theorem uniformDual :
    ∃ D : ℝ, 0 < D ∧ ∀ (g : Move G) (v : Eucl (RealLie G)),
      (∀ y ∈ b.moved A g, ∃ z : ℤ, ⟪v,y⟫_ℝ = z) →
      ∃ w ∈ b.moved A g, ‖w‖ = D * ‖v‖ := by
  classical
  choose m hm using b.kill_grid
  let M : Matrix ι ι ℤ := Matrix.of m
  let β (g : Move G) := b.e.map (g.toLinearEquiv.trans A.J)
  have test (g : Move G) (i j : ι) :
      ⟪A.reflection (β g j),β g i⟫_ℝ = (M i j : ℝ) :=
    (A.gram g _ _).trans (hm i j)
  refine ⟨_,gram_det _ _ _ (test (LieEquiv.refl)),fun g v => ?_⟩
  exact gram_dual (b.moved A g) (β g) (fun i => Submodule.subset_span (Set.mem_range_self _))
    A.reflection M (test g) v

end LieFrame
end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.LieFrame.uniformDual
