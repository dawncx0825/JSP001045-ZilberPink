import JSP1045.PinkThetaGenerate
import JSP1045.PinkThetaGrid

/-! The fourth power of the norm of a common multiplier is the ratio
of the two Siegel heights. Use the finite theta orbit to determine it. -/
noncomputable section
namespace JSP1045.Jacobi
open Matrix OAI.NumberTheory.Transcendence.Exponential.Siegel ThetaSpace
open scoped Matrix.Norms.Elementwise
variable {g : ℕ} {τ σ : Mat g} [BasisBounds.{0}] (G : Grid g)

private lemma transport_max (P : Gamma g) (h : IsSiegel τ) (e : P.act τ = σ)
    {F : JacFn g} (hf : F ∈ family g G.L) :
    ∃ H ∈ family g G.L, ‖F τ 0‖ ^ 4 * ht τ = ‖H σ 0‖ ^ 4 * ht σ := by
  obtain ⟨s,a,b⟩ := Sp.valid P h G.L G.even
  obtain ⟨H,hh,u⟩ := b _ hf
  have c := u 0
  rw [mulVec_zero] at c
  refine ⟨H,hh,?_⟩
  rw [← e,c,norm_mul,a]; ring

theorem common_norm (P : Gamma g) (h : IsSiegel τ) (e : P.act τ = σ) {c : ℂ}
    (r : ∀ u : Vect g, Level G.L u → thetaF u τ 0 = c * thetaF u σ 0) :
    ht σ = ‖c‖ ^ 4 * ht τ := by
  classical
  have k := P.siegel h
  rw [e] at k
  have rev : P⁻¹.act σ = τ := by rw [← e,← Gamma.mul_act _ _ h,mul_inv_cancel,Gamma.one_act]
  have eq (F) (hf : F ∈ family g G.L) : F τ 0 = c * F σ 0 := by
    obtain ⟨v,l,s,-,rfl⟩ := hf
    dsimp only
    rw [r v l,mul_left_comm]
  let T := (finite_family g G.level_ne).toFinset
  have m (F) : F ∈ T ↔ F ∈ family g G.L := Set.Finite.mem_toFinset _
  obtain ⟨i,hi⟩ := grid_nonzero G k 0
  have n : thetaF i.val.vec σ 0 ≠ 0 := by rw [thetaF_const]; exact hi
  have t := (m _).mpr (G.level i).family
  obtain ⟨F,hf,w⟩ := Finset.exists_max_image T (fun H => ‖H σ 0‖) ⟨_,t⟩
  have pos : 0 < ‖F σ 0‖ ^ 4 := pow_pos ((norm_pos_iff.mpr n).trans_le (w _ t)) _
  apply (mul_left_cancel₀ pos.ne')
  apply le_antisymm
  · obtain ⟨H,hh,a⟩ := transport_max G P⁻¹ k rev ((m _).mp hf)
    rw [a,eq H hh,norm_mul,mul_pow,mul_comm (‖c‖ ^ 4),mul_assoc]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (w H ((m H).mpr hh)) _)
      (mul_nonneg (by positivity) h.ht_pos.le)
  · obtain ⟨H,hh,a⟩ := transport_max G P h e ((m _).mp hf)
    rw [eq F ((m F).mp hf),norm_mul,mul_pow,mul_comm (‖c‖ ^ 4),mul_assoc] at a
    rw [a]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (w H ((m H).mpr hh)) _) k.ht_pos.le
end JSP1045.Jacobi
#print axioms JSP1045.Jacobi.common_norm
