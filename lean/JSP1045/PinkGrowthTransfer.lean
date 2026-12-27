import OAI.NumberTheory.Transcendence.Arith.Geometry.Transference
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import JSP1045.PinkGrowthShort

/-! Duality bounds for a varying metric on a fixed Lie lattice.
The only denominator is for the inverse of the fixed bilinear form. -/

noncomputable section
namespace JSP1045.PinkGrowth
open OAI.NumberTheory.Transcendence.Arith
open Module Submodule
open scoped InnerProductSpace

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

lemma span_of_rounding (L : Submodule ℤ V) {R : ℝ} (hr : 0 < R)
    (h : ∀ x : V, ∃ z ∈ L, ‖z - x‖ ≤ R) : low (L : Set V) (‖·‖) (3 * R) = ⊤ := by
  let S := low (L : Set V) (‖·‖) (3 * R)
  apply Submodule.orthogonal_eq_bot_iff.mp
  apply eq_bot_iff.mpr
  intro v hv
  change v = 0
  by_contra ne
  have pv := norm_pos_iff.mpr ne
  let x := (2 * R / ‖v‖) • v
  have hx : x ∈ Sᗮ := Sᗮ.smul_mem _ hv
  have eq : ‖x‖ = 2 * R := by
    unfold x; rw [norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ pv.ne']
  obtain ⟨z,hz,le⟩ := h x
  have hz' : z ∈ S := subset_span ⟨hz,by
    change ‖z‖ ≤ 3 * R
    linarith [norm_sub_norm_le z x]⟩
  have hsq := norm_sub_sq_eq_norm_sq_add_norm_sq_real (S.inner_right_of_mem_orthogonal hz' hx)
  nlinarith [sq_nonneg ‖z‖,pow_le_pow_left₀ (norm_nonneg _) le 2]

theorem span_by_duality (L : Submodule ℤ V) {D u : ℝ} (hd : 0 < D) (hu : 0 < u)
    (hm : ∀ z ∈ L, z ≠ 0 → u ≤ ‖z‖)
    (dual : ∀ y : V, (∀ z ∈ L, ∃ n : ℤ, ⟪y,z⟫_ℝ = n) →
      ∃ w ∈ L, ‖w‖ = D * ‖y‖) (n : 0 < finrank ℝ V) :
    low (L : Set V) (‖·‖) ((6 * D * (finrank ℝ V : ℝ)^2) / u) = ⊤ := by
  let H := u / (2 * D)
  have pos : 0 < H := by unfold H; positivity
  have scale : (6 * D * (finrank ℝ V : ℝ)^2) / u = 3 * ((finrank ℝ V : ℝ)^2 / H) := by
    unfold H
    field_simp
    <;> ring
  rw [scale]
  refine span_of_rounding L (by positivity) fun x =>
    TransferLaws.assemblyStep.euclidean L x H pos fun y hy hz => ?_
  obtain ⟨w,hw,ew⟩ := dual y hz
  have z : y = 0 := by
    by_contra ne
    have pw : w ≠ 0 := norm_pos_iff.mp (ew.symm ▸ mul_pos hd (norm_pos_iff.mpr ne))
    have ht := (le_div_iff₀ (show 0 < 2 * D by positivity)).mp hy
    nlinarith [hm w hw pw]
  exact ⟨0,by simp [z]⟩

end
end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.span_by_duality
