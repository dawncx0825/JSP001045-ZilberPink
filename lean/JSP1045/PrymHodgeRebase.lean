module
import all OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.LimitCalculus
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.RWeight
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Sub

/-! Transport of the two limiting filtrations to a rationally marked frame. -/
@[expose] public section
noncomputable section
namespace JSP1045.Prym.Disk
open Matrix OAI.NumberTheory.Transcendence Groups MumfordTate.Spec PeriodBounds.SchwarzBounds
variable {n : Type} [Fintype n] [DecidableEq n] {N R : Matrix n n ℂ}
    {F : Filtration n} {w : ℤ}

theorem rebase (U : GL n ℂ) (rat : IsRationalPoint ℚ U.val)
    (e : U.val * N = R * U.val)
    (l : Lowers N F) (h : ∃ M : MHS n, M.F = F ∧ M.W = fun j => mw N (j - w)) :
    Lowers R (push U.val F) ∧
    ∃ Y : MHS n, Y.F = push U.val F ∧ Y.W = fun j => mw R (j - w) := by
  constructor
  · rintro p _ ⟨x,hx,rfl⟩
    refine ⟨N *ᵥ x,l p x hx,?_⟩
    rw [mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,e,mulVec_mulVec]
  obtain ⟨M,rfl,a⟩ := h
  have ker : M.IsSub U.val.mulVecLin.ker := by
    refine MHS.isSub_iff.mpr ⟨rat.definedOver_ker,fun t => ?_⟩
    rw [LinearMap.ker_eq_bot.mpr (show Function.Injective U.val.mulVecLin from
      mulVec_injective_iff_isUnit.mpr U.isUnit)]
    intro v hv
    change v = 0 at hv
    rw [hv,mulVec_zero]
    exact zero_mem _
  refine ⟨M.map rat (mulVec_surjective_iff_isUnit.mpr U.isUnit) ker,rfl,funext fun j => ?_⟩
  change (M.W j).map U.val.mulVecLin = _
  rw [a]
  refine le_antisymm (Limit.mw_map e _) ?_
  have rev : U⁻¹.val * R = N * U⁻¹.val := by
    apply U.isUnit.mul_left_cancel
    rw [← Matrix.mul_assoc,Units.mul_inv,one_mul,← Matrix.mul_assoc,e,Matrix.mul_assoc,
      Units.mul_inv,mul_one]
  intro v hv
  refine ⟨_,Limit.mw_map rev _ ⟨v,hv,rfl⟩,?_⟩
  rw [mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,Units.mul_inv,one_mulVec]

end JSP1045.Prym.Disk
#print axioms JSP1045.Prym.Disk.rebase
