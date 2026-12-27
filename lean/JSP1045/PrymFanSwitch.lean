import JSP1045.PrymLimitMark

/-! A continuous selector on the punctured interval, taking both
endpoint values arbitrarily close to zero. It lets one compare two
limiting markings by restriction of one single approaching path. -/
noncomputable section
namespace JSP1045.Prym.Fan
open Filter _root_.Topology Set
open scoped unitInterval Real

def select (i : I) : I := ⟨(Real.cos ((i:ℝ)⁻¹ * π) + 1) / 2,
  by constructor <;> linarith [Real.neg_one_le_cos ((i:ℝ)⁻¹ * π),Real.cos_le_one ((i:ℝ)⁻¹ * π)]⟩

lemma select_cont : ContinuousOn select (Ioi 0) := by
  intro i hi
  have ne : (i:ℝ) ≠ 0 := (show (0:ℝ) < i from hi).ne'
  apply IsEmbedding.subtypeVal.continuousWithinAt_iff.mpr
  change ContinuousWithinAt (fun t : I => (Real.cos ((t:ℝ)⁻¹ * π) + 1) / 2) _ _
  have a : ContinuousAt (fun t : I => (t:ℝ)⁻¹ * π) i :=
    (continuous_subtype_val.continuousAt.inv₀ ne).mul continuousAt_const
  exact (((Real.continuous_cos.continuousAt.comp a).add continuousAt_const).div_const
    (2:ℝ)).continuousWithinAt

theorem visits {a : I} (ha : a = 0 ∨ a = 1) : ∃ᶠ t in 𝓝[>] (0:I), select t = a := by
  intro e
  obtain ⟨u,hu,k⟩ := (nhdsGT_basis_Ioc_of_exists_gt ⟨(1:I),zero_lt_one⟩).mem_iff.mp e
  have up : (0:ℝ) < u := hu
  obtain ⟨n,hn⟩ := exists_nat_gt (u:ℝ)⁻¹
  have f (m : ℝ) (em : (u:ℝ)⁻¹ < m) : (Real.cos (m*π) + 1) / 2 ≠ (a:ℝ) := by
    have mp := (inv_pos.mpr up).trans em
    have le : m⁻¹ ≤ (u:ℝ) := (inv_lt_comm₀ mp up).mpr em |>.le
    let i : I := ⟨m⁻¹, (inv_pos.mpr mp).le,le.trans u.prop.2⟩
    have q : i ∈ Ioc (0:I) u := ⟨inv_pos.mpr mp,le⟩
    intro h
    apply k q
    apply Subtype.ext
    change (Real.cos ((m⁻¹)⁻¹ * π) + 1) / 2 = _
    rw [inv_inv,h]
  rcases ha with rfl|rfl
  · apply f (2*n+1) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    rw [show (2*n+1:ℝ)*π = n*(2*π)+π by ring,Real.cos_nat_mul_two_pi_add_pi]
    norm_num
  apply f (2*n) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [show (2*n:ℝ)*π = n*(2*π) by ring,Real.cos_nat_mul_two_pi]
  norm_num

end JSP1045.Prym.Fan
#print axioms JSP1045.Prym.Fan.visits
