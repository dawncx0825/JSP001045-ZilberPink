import JSP1045.PrymDivGenericVector
import OAI.NumberTheory.Transcendence.Groups.RSys.Rect
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! A single denominator across all columns preserves both the
joint image and the Hodge support on any selected subset. -/
noncomputable section
set_option maxHeartbeats 155000
namespace JSP1045.Prym.Graph.Generic
open Matrix Function
open scoped nonZeroDivisors

variable {A B n l r : Type} [CommRing A] [CommRing B] [IsDomain A]
    [Fintype l] [Fintype n] [Fintype r]

theorem clear_target (v : r → l → FractionRing A) :
    ∃ (b : A) (M : Matrix l r A), b ≠ 0 ∧ ∀ {C : Type} [Field C]
      (s : FractionRing A →+* C) {t : A →+* C}, s.comp (algebraMap A (FractionRing A)) = t →
        t b ≠ 0 ∧ ∀ j, (M.map t).col j = t b • (s ∘ v j) := by
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite A⁰
    (fun p : l × r => v p.2 p.1)
  choose w hw using hb
  refine ⟨b.val,Matrix.of (fun i j => w (i,j)),nonZeroDivisors.ne_zero b.prop,?_⟩
  intro C _ s t h
  subst t
  refine ⟨(IsLocalization.map_units (FractionRing A) b |>.map s).ne_zero,?_⟩
  intro j
  funext i
  change s (algebraMap A (FractionRing A) (w (i,j))) =
    s (algebraMap A (FractionRing A) b.val) * s (v j i)
  rw [← map_mul]
  exact congrArg s ((hw (i,j)).trans (Algebra.smul_def _ _))

theorem joint_clear {C : Type} [Field C]
    (X : Matrix n r C) (Y : Matrix l r C) {c : C} (hc : c ≠ 0) :
    (fromRows (c • X) (c • Y)).mulVecLin.range = (fromRows X Y).mulVecLin.range := by
  have e : fromRows (c • X) (c • Y) = c • fromRows X Y := by ext (i|i) j <;> rfl
  rw [e]
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    exact ⟨c • v,by rw [mulVecLin_apply,mulVecLin_apply,mulVec_smul,smul_mulVec]⟩
  rintro _ ⟨v,rfl⟩
  exact ⟨c⁻¹ • v,by rw [mulVecLin_apply,mulVecLin_apply,smul_mulVec,mulVec_smul,
      smul_inv_smul₀ hc]⟩

end JSP1045.Prym.Graph.Generic
#print axioms JSP1045.Prym.Graph.Generic.clear_target
#print axioms JSP1045.Prym.Graph.Generic.joint_clear
