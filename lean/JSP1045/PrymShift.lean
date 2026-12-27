/-
SPDX-License-Identifier: Apache-2.0
The change of basis is adapted from OpenAI/math (OpenAI and contributors),
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Coefficients/SymMonodromy.lean
Here the action is on the original rank-two space without a symmetric power.
-/
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreSystem
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.TensorMonodromy

noncomputable section
namespace JSP1045.Prym
open Matrix OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Coefficients FlagGeneration.CurveDetection

private lemma direct (W : Submodule ℂ (Fin 2 → ℂ))
    (u : ∀ v ∈ W, (!![1,1;0,1] : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v ∈ W)
    (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : ∀ v ∈ W, T *ᵥ v ∈ W)
    (c : T 1 0 ≠ 0) : W = ⊥ ∨ W = ⊤ := by
  refine or_iff_not_imp_left.mpr fun hn => ?_
  obtain ⟨x,hx,nx⟩ := (Submodule.ne_bot_iff _).mp hn
  have e : ![(1:ℂ),0] ∈ W := by
    by_cases z : x 1 = 0
    · have h : x 0 ≠ 0 := fun a => nx (by ext i; fin_cases i <;> simp [a,z])
      convert W.smul_mem (x 0)⁻¹ hx using 1
      ext i; fin_cases i <;> simp [z,h]
    · convert W.smul_mem (x 1)⁻¹ (W.sub_mem (u x hx) hx) using 1
      ext i; fin_cases i <;> simp [vecHead,vecTail,dotProduct,Fin.sum_univ_two,z]
  have f : ![(0:ℂ),1] ∈ W := by
    convert W.smul_mem (T 1 0)⁻¹ (W.sub_mem (hT _ e) (W.smul_mem (T 0 0) e)) using 1
    ext i; fin_cases i <;> simp [vecHead,vecTail,mulVec,dotProduct,Fin.sum_univ_two,c]
  apply top_unique
  intro v _
  convert W.add_mem (W.smul_mem (v 0) e) (W.smul_mem (v 1) f) using 1
  ext i; fin_cases i <;> simp

theorem transverse_rich {H : Hall} {V : ArithmeticSystem 2 H (Fin 2)}
    (h : HasTransverseShifts V) : Rich V := by
  obtain ⟨g,⟨s,t,e,u⟩,p,q,f,ne⟩ := h
  rw [rich_irreducible_iff]
  intro R a
  let W := R.comap g.val.mulVecLin
  have stable (x y z) : ∀ v ∈ W,
      ((g⁻¹).val * (V.shift x y z).val.map (algebraMap ℚ ℂ) * g.val) *ᵥ v ∈ W := by
    intro v hv
    change g.val *ᵥ _ *ᵥ v ∈ R
    rw [mulVec_mulVec, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul, ← mulVec_mulVec]
    exact a x y z _ hv
  have hu := stable s t e
  rw [u] at hu
  rcases direct W hu _ (stable p q f) ne with hw|hw
  · left
    apply bot_unique
    intro x hx
    have hv : g.inv *ᵥ x ∈ W := by
      change g.val *ᵥ g.inv *ᵥ x ∈ R
      simpa [mulVec_mulVec] using hx
    rw [hw,Submodule.mem_bot] at hv
    have r := congrArg (g.val *ᵥ ·) hv
    simpa [mulVec_mulVec] using r
  · right
    apply top_unique
    intro x _
    have hv : g.inv *ᵥ x ∈ W := hw.symm ▸ Submodule.mem_top
    change g.val *ᵥ g.inv *ᵥ x ∈ R at hv
    simpa [mulVec_mulVec] using hv

end JSP1045.Prym
#print axioms JSP1045.Prym.transverse_rich
