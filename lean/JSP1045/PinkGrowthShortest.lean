import JSP1045.PinkGrowthOrthogonal
import Mathlib.Algebra.Module.ZLattice.Basic

/-! Minima of moving lattices. Continuity follows by comparing the two norms
with the operator norm of the transition. -/
noncomputable section
namespace JSP1045.PinkGrowth
open Set Filter Topology Module
open scoped InnerProductSpace

variable {E V X : Type} [AddCommGroup E] [Module ℝ E] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [TopologicalSpace X]

lemma shortest_mem (L : Submodule ℤ V) [DiscreteTopology L]
    {w : V} (hw : w ∈ L) (nw : w ≠ 0) :
    ∃ v ∈ L, v ≠ 0 ∧ ∀ y ∈ L, y ≠ 0 → ‖v‖ ≤ ‖y‖ := by
  let S := Metric.closedBall (0 : V) ‖w‖ ∩ (L : Set V)
  have h : S.Finite := by
    change ((_ : Set V) ∩ L.toAddSubgroup).Finite
    have : DiscreteTopology L.toAddSubgroup := (inferInstance : DiscreteTopology L)
    exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall inferInstance
  have a : (S \ {0}).Nonempty := ⟨w,⟨mem_closedBall_zero_iff.mpr le_rfl,hw⟩,nw⟩
  obtain ⟨v,hv,m⟩ := Set.exists_min_image _ (‖·‖) (h.diff) a
  refine ⟨v,hv.1.2,hv.2,fun y hy ny => ?_⟩
  by_cases b : ‖y‖ ≤ ‖w‖
  · exact m y ⟨⟨mem_closedBall_zero_iff.mpr b,hy⟩,ny⟩
  exact (mem_closedBall_zero_iff.mp hv.1.1).trans (le_of_not_ge b)

theorem moving_min (D : X → E ≃ₗ[ℝ] V)
    (c : ∀ v, Continuous (fun x => D x v))
    (d : ∀ x v, Continuous (fun y => D x ((D y).symm v)))
    (L : Set E) (a : ∀ x, ∃ u ∈ L, u ≠ 0 ∧
      ∀ v ∈ L, v ≠ 0 → ‖D x u‖ ≤ ‖D x v‖) :
    ∃ size : X → ℝ, Continuous size ∧ (∀ x, 0 < size x) ∧
      ∀ x, (∃ u ∈ L, u ≠ 0 ∧ ‖D x u‖ = size x) ∧
        (∀ v ∈ L, v ≠ 0 → size x ≤ ‖D x v‖) := by
  choose f hf ne m using a
  let s x := ‖D x (f x)‖
  have p (x) : 0 < s x := norm_pos_iff.mpr (by simpa using ne x)
  refine ⟨s,continuous_iff_continuousAt.mpr fun x => ?_,p,
    fun x => ⟨⟨f x,hf x,ne x,rfl⟩,m x⟩⟩
  refine tendsto_order.2 ⟨fun a ha => ?_,fun b hb => ?_⟩
  · let T (y) := ((D y).symm.trans (D x)).toLinearMap.toContinuousLinearMap
    let I := ContinuousLinearMap.id ℝ V
    have ct : ContinuousAt T x := continuousAt_clm_apply.mpr fun v => (d x v).continuousAt
    have r : T x = I := ContinuousLinearMap.ext fun v => (D x).apply_symm_apply v
    have k : ContinuousAt (fun y => (‖T y - I‖ + 1) * a) x :=
      ((ct.sub continuousAt_const).norm.add continuousAt_const).mul continuousAt_const
    filter_upwards [k.eventually (gt_mem_nhds (show (‖T x - I‖ + 1) * a < s x by simpa [r]))]
      with y hy
    have u := (T y - I).le_opNorm (D y (f y))
    change ‖D x ((D y).symm (D y (f y))) - D y (f y)‖ ≤ _ at u
    rw [(D y).symm_apply_apply] at u
    have lo : s x ≤ (‖T y - I‖ + 1) * s y := by
      apply (m x _ (hf y) (ne y)).trans
      unfold s
      linarith [norm_sub_norm_le (D x (f y)) (D y (f y))]
    exact lt_of_mul_lt_mul_left (lt_of_lt_of_le hy lo) (by positivity)
  · filter_upwards [((c (f x)).norm.continuousAt (x := x)).eventually (gt_mem_nhds hb)]
      with y hy
    exact lt_of_le_of_lt (m y _ (hf x) (ne x)) hy

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.shortest_mem
#print axioms JSP1045.PinkGrowth.moving_min
