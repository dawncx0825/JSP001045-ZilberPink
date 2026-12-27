import JSP1045.PrymNearEndAxis

/-! Two extensions of the same local inverse are joined by a path
which is constant on the entire germ of the zero divisor. -/
noncomputable section
namespace JSP1045.Prym.Near
open Set Filter Topology Metric Function
open scoped unitInterval

theorem join_time {X : Type} [TopologicalSpace X] (f g : C(ℂ,X))
    (h : ∀ᶠ z in 𝓝 (0 : ℂ), f z = g z) :
    ∃ j : C(I × ℂ,X), (∀ z, j (0,z) = f z) ∧ (∀ z, j (1,z) = g z) ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), ∀ i, j (i,z) = f z := by
  obtain ⟨r,p,k⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  have pos (w : ℂ) : 0 < max r ‖w‖ := p.trans_le (le_max_left ..)
  let l : C(ℂ,ℂ) := ⟨fun w => (r / max r ‖w‖) • w,
    (continuous_const.div (continuous_const.max continuous_norm) (fun w => (pos w).ne')).smul continuous_id⟩
  have fix (w : ℂ) (hw : w ∈ closedBall 0 r) : l w = w := by
    change (r / max r ‖w‖) • w = w
    rw [max_eq_left (mem_closedBall_zero_iff.mp hw),div_self p.ne',one_smul]
  have eq (w) : f (l w) = g (l w) := by
    apply k
    rw [mem_closedBall_zero_iff]
    change ‖(r / max r ‖w‖) • w‖ ≤ r
    rw [norm_smul,Real.norm_of_nonneg (div_pos p (pos w)).le]
    exact (mul_le_mul_of_nonneg_left (le_max_right r ‖w‖)
      (div_pos p (pos w)).le).trans_eq (div_mul_cancel₀ r (pos w).ne')
  let u : C(I × ℂ,ℂ) := ⟨fun w => l w.2 + |2 * (w.1:ℝ) - 1| • (w.2 - l w.2),by fun_prop⟩
  let j : C(I × ℂ,X) := ⟨fun w => if 2 * (w.1:ℝ) ≤ 1 then f (u w) else g (u w),
    (f.continuous.comp u.continuous).if_le (g.continuous.comp u.continuous)
      (by fun_prop) continuous_const (by
        intro w e
        change 2 * (w.1:ℝ) = 1 at e
        have q : u w = l w.2 := by simp [u,e]
        exact show f (u w) = g (u w) by rw [q,eq])⟩
  refine ⟨j,?_,?_,?_⟩
  · intro z
    simp [j,u,add_comm]
  · intro z
    norm_num [j,u,add_comm]
  filter_upwards [closedBall_mem_nhds (0 : ℂ) p] with z hz
  intro i
  have q : u (i,z) = z := by simp [u,fix z hz]
  change (if 2 * (i:ℝ) ≤ 1 then f (u (i,z)) else g (u (i,z))) = f z
  rw [q,show f z = g z from k hz,ite_self]

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.join_time
