import JSP1045.PrymTailExact

/-! A unipotent conjugacy orbit cannot approach zero unless the original
matrix is zero. This gives uniqueness without a bound on the winding. -/
noncomputable section
set_option maxHeartbeats 240000
namespace JSP1045.Prym
open Matrix Filter _root_.Topology
open OAI.AlgebraicGeometry.ZilberPink HodgeMetric
open scoped Matrix.Norms.Elementwise
variable {n α : Type} [DecidableEq n] [Fintype n] {l : Filter α} [l.NeBot]
    {z : α → ℂ} {N : Matrix n n ℂ}

lemma orbit_zero (nil : IsNilpotent N) {X : Matrix n n ℂ}
    (t : Tendsto (fun i => wave N (-z i) * X * wave N (z i)) l (𝓝 0)) : X = 0 := by
  have h : ∃ k : ℕ, ∀ a b : ℕ, k ≤ a + b → N^a * X * N^b = 0 := by
    obtain ⟨m,hm⟩ := nil
    refine ⟨m+m,fun a b p => ?_⟩
    rcases le_or_gt m a with u|u
    · rw [pow_eq_zero_of_le u hm,zero_mul,zero_mul]
    rw [pow_eq_zero_of_le (by omega : m ≤ b) hm,mul_zero]
  obtain ⟨k,h⟩ := h
  open scoped Matrix.Norms.Operator in
    have c (w : ℂ) : Commute N (wave N w) := ((Commute.refl N).smul_right w).exp_right
  induction k generalizing X with
  | zero => simpa using h 0 0 le_rfl
  | succ k ih =>
    have left : N * X = 0 := by
      apply ih
      · have v := t.const_mul N
        rw [mul_zero] at v
        apply v.congr
        intro i
        rw [← mul_assoc,← mul_assoc,(c _).eq,mul_assoc (wave N _)]
      intro a b p
      rw [← mul_assoc,← pow_succ]
      exact h _ _ (by omega)
    have right : X * N = 0 := by
      apply ih
      · have v := t.mul_const N
        rw [zero_mul] at v
        apply v.congr
        intro i
        rw [mul_assoc _ (wave N _),← (c _).eq,← mul_assoc,mul_assoc _ X]
      intro a b p
      rw [← mul_assoc _ X N,mul_assoc _ N,← pow_succ']
      exact h _ _ (by omega)
    have com : Commute X N := right.trans left.symm
    open scoped Matrix.Norms.Operator in
      have w (u : ℂ) : Commute X (wave N u) := (com.smul_right u).exp_right
    refine tendsto_nhds_unique tendsto_const_nhds (t.congr (fun i => ?_))
    rw [mul_assoc,(w _).eq,← mul_assoc,← wave_add,neg_add_cancel,wave_zero,one_mul]

theorem frame_unique (nil : IsNilpotent N) {P : α → GL n ℂ} {A B C : GL n ℂ}
    (a : Tendsto (fun i => waveUnit N (-z i) * A * P i) l (𝓝 C))
    (b : Tendsto (fun i => waveUnit N (-z i) * B * P i) l (𝓝 C)) :
    A = B := by
  have v := (a.mul b.inv)
  rw [mul_inv_cancel] at v
  have w := (Units.continuous_val.tendsto _ |>.comp v).sub_const (1 : Matrix n n ℂ)
  rw [Units.val_one,sub_self] at w
  suffices h : (A * B⁻¹).val - 1 = 0 by
    exact mul_inv_eq_one.mp (Units.ext (sub_eq_zero.mp h))
  apply orbit_zero (z := z) (l := l) nil
  apply w.congr
  intro i
  simp only [Function.comp_apply,_root_.mul_inv_rev,inv_inv,← mul_assoc,mul_inv_cancel_right,
    waveUnit_neg]
  simp only [Units.val_mul]
  change wave N (-z i) * _ * _ * wave N (z i) - 1 = _
  rw [mul_sub,mul_one,sub_mul,← wave_add,neg_add_cancel,wave_zero,← mul_assoc]

end JSP1045.Prym
#print axioms JSP1045.Prym.frame_unique
