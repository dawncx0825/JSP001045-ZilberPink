import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Expresses

/-! Coordinates in the anti-invariant summand obtained from a
matrix for the involution and a basis of the kernel of τ+1. -/
noncomputable section
namespace JSP1045.Prym
open OAI.NumberTheory.Transcendence Matrix Module
variable {n k : Type} [Fintype n] [DecidableEq n] [Fintype k]
    {V : Type} [AddCommGroup V] [Module ℚ V]
    {T : Module.End ℚ V} {b : Basis n ℚ V} {τ : Matrix n n ℚ}

omit [DecidableEq n] in
lemma expressed (ht : Expresses τ (T ∘ b) b) (v : n → ℚ) :
    T (Fintype.linearCombination ℚ b v) = Fintype.linearCombination ℚ b (τ *ᵥ v) := by
  simpa only [Fintype.linearCombination_apply,map_sum,map_smul,Function.comp_apply]
    using ht.mulVec v

theorem eigen_basis [DecidableEq k] (ht : Expresses τ (T ∘ b) b)
    {F : Matrix n k ℚ} (inj : Function.Injective F.mulVec)
    (hf : LinearMap.range (Matrix.toLin' F) = LinearMap.ker (Matrix.toLin' (τ + 1))) :
    ∃ d : (k → ℚ) ≃ₗ[ℚ] LinearMap.ker (T + 1),
      ∀ v, (d v).val = Fintype.linearCombination ℚ b (F *ᵥ v) := by
  let a := Fintype.linearCombination ℚ b
  have ha := b.formsBasis.bijective_linearCombination
  have mem (v) : a v ∈ LinearMap.ker (T + 1) ↔ v ∈ LinearMap.range (Matrix.toLin' F) := by
    rw [hf,LinearMap.mem_ker,LinearMap.mem_ker]
    change T (a v) + a v = 0 ↔ (τ + 1) *ᵥ v = 0
    rw [add_mulVec,one_mulVec,show T (a v) = a (τ *ᵥ v) from expressed ht v,← map_add]
    exact ⟨fun h => ha.injective (h.trans (map_zero a).symm),fun h => by rw [h,map_zero]⟩
  let u := (a.comp (Matrix.toLin' F)).codRestrict (LinearMap.ker (T + 1))
    (fun v => (mem _).mpr ⟨v,rfl⟩)
  have hu : Function.Bijective u := by
    refine ⟨fun _ _ e => inj (ha.injective (congrArg Subtype.val e)),?_⟩
    rintro ⟨w,hw⟩
    obtain ⟨v,rfl⟩ := ha.surjective w
    obtain ⟨z,rfl⟩ := (mem _).mp hw
    exact ⟨z,rfl⟩
  exact ⟨LinearEquiv.ofBijective u hu,fun _ => rfl⟩

end JSP1045.Prym
#print axioms JSP1045.Prym.eigen_basis
