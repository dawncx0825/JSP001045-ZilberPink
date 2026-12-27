import JSP1045.PanelGauge
import OAI.NumberTheory.Transcendence.Groups.Hodge.WeightGrading

/-! Normalization of the weight flag by a rational change of frame. -/
noncomputable section
namespace JSP1045.PanelGauge

open Matrix
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

variable {n : Type} [Fintype n] [DecidableEq n]

private lemma standard_complex (d : n → ℤ) (p : ℤ) :
    vecSpan (algebraMap ℚ ℂ) (std d p) = std d p := by
  rw [(Shows.one (R := ℚ)).span p,vecSpan_span_range,(Shows.one (R := ℂ)).span p]
  congr 2
  ext i j
  simp [vecMap_apply,col_apply,Matrix.one_apply]

theorem weights (M : MHS n) :
    ∃ (C : GL n ℚ) (w : n → ℤ), ∀ p, (move M C).W p = std (-w) (-p) := by
  let F : Tape ℚ n := fun p => M.rationalWeight (-p)
  have hf : OAI.NumberTheory.PadicHodge.FiniteFiltration F := by
    refine ⟨fun _ _ h => M.mono_rationalWeight (neg_le_neg h),?_,?_⟩
    · obtain ⟨i,hi⟩ := M.opposed.botW
      exact ⟨-i, by simp only [F,neg_neg]; exact ((M.eq_rationalWeight_iff i _).mpr
        ((vecSpan_bot _).trans hi.symm)).symm⟩
    · obtain ⟨i,hi⟩ := M.opposed.topW
      exact ⟨-i, by simp only [F,neg_neg]; exact ((M.eq_rationalWeight_iff i _).mpr
        ((vecSpan_top _).trans hi.symm)).symm⟩
  obtain ⟨d,A,hA⟩ := exists_shows hf
  let C : GL n ℚ := hA.unit.unit⁻¹
  refine ⟨C,-d,fun p => ?_⟩
  change (M.W p).map (C.val.map (algebraMap ℚ ℂ)).mulVecLin = _
  rw [neg_neg, ← M.vecSpan_rationalWeight p, ← vecSpan_map, ← standard_complex d]
  apply congrArg
  have he : push C.val F = std d := by
    rw [← hA.eq, ← push_mul]
    have e : C.val * A = 1 := hA.unit.unit.inv_val
    rw [e, push_one]
  simpa only [push,F,neg_neg] using congrFun he (-p)

end JSP1045.PanelGauge
#print axioms JSP1045.PanelGauge.weights
