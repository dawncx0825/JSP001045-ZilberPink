/-
SPDX-License-Identifier: Apache-2.0
The Deligne piece calculation adapts OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/FlagGeneration/FlagRealization/NilpotentAction.lean
Changes for JSP1045. Use both indices to prove that the image of the
residue is a mixed Hodge substructure, and form the quotient.
-/
import OAI.NumberTheory.Transcendence.Groups.Hodge.Tensor
import OAI.NumberTheory.Transcendence.Groups.Hodge.Sub
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.RWeight
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VDefs

noncomputable section
set_option maxHeartbeats 240000
namespace JSP1045.Prym
open Matrix OAI.NumberTheory.Transcendence Groups MumfordTate.Spec
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {N : Matrix n n ℂ} (M : MHS n)

theorem image_hodge (rat : IsRationalPoint ℚ N) (low : Lowers N M.F)
    (w : ∀ j, (M.W j).map N.mulVecLin ≤ M.W (j-2)) :
    M.IsSub N.mulVecLin.range := by
  have f (p) : (M.F p).map N.mulVecLin ≤ M.F (p-1) := by
    rintro _ ⟨v,hv,rfl⟩
    exact low p v hv
  have le (i) : (M.piece i).map N.mulVecLin ≤ M.piece (i-(1,1)) := by
    unfold MHS.piece
    rw [← delignePiece_shift]
    refine map_delignePiece_le _ w f (fun q => ?_) i
    rw [← rat.conjSub_map]
    exact conjSub.monotone (f q)
  refine MHS.isSub_iff.mpr ⟨rat.definedOver_range,fun t => ?_⟩
  rintro _ ⟨v,rfl⟩
  have a : ⊤ ≤ N.mulVecLin.range.comap ((M.action t).val.mulVecLin.comp N.mulVecLin) := by
    rw [← M.iSup_piece]
    refine iSup_le fun i x hx => ?_
    change (M.action t).val *ᵥ (N *ᵥ x) ∈ N.mulVecLin.range
    have hx' := M.action_mulVec t (le i ⟨x,hx,rfl⟩)
    rw [← Matrix.mulVecLin_apply N x,hx']
    exact Submodule.smul_mem _ _ (show N *ᵥ x ∈ N.mulVecLin.range from ⟨x,rfl⟩)
  exact a (Submodule.mem_top (x := v))

theorem quotient_hodge (rat : IsRationalPoint ℚ N) (low : Lowers N M.F)
    (wt : ∀ j, M.W j = mw N j) (B : Matrix m n ℂ) (br : IsRationalPoint ℚ B)
    (sur : Function.Surjective B.mulVec) (e : B.mulVecLin.ker = N.mulVecLin.range) :
    ∃ Y : MHS m, (∀ j, Y.W j = (M.W j).map B.mulVecLin) ∧
      (∀ p, Y.F p = (M.F p).map B.mulVecLin) := by
  have k : M.IsSub B.mulVecLin.ker := by
    rw [e]
    apply image_hodge M rat low
    intro j
    rw [wt,wt]
    rintro _ ⟨x,hx,rfl⟩
    exact mw_lower hx
  exact ⟨M.map br sur k,fun _ => rfl,fun _ => rfl⟩

end JSP1045.Prym
#print axioms JSP1045.Prym.quotient_hodge
