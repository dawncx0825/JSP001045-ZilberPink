import OAI.AlgebraicGeometry.ZilberPink.Coefficients.ModerateGrowth
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMaps
import OAI.NumberTheory.Transcendence.Groups.Hodge.Sub
import OAI.NumberTheory.Transcendence.Groups.RationalPoint
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus

/-! Independent changes of the Betti and de Rham frames of a marked panel. -/
noncomputable section
namespace JSP1045
namespace PanelGauge

open Matrix
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
open OAI.AlgebraicGeometry.ZilberPink.Coefficients

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n]
local notation "gl" => GeneralLinearGroup.map

def move (M : MHS n) (C : GL n ℚ) : MHS n :=
  M.map (f := (gl (algebraMap ℚ ℂ) C).val) (isRationalPoint_matrix_iff_range.mpr ⟨C.val,rfl⟩)
    (mulVec_surjective_iff_isUnit.mpr (Units.isUnit _)) (by
      have hi := mulVec_injective_of_isUnit (gl (algebraMap ℚ ℂ) C).isUnit
      rw [LinearMap.ker_eq_bot.mpr hi]
      apply MHS.isSub_iff.mpr
      exact ⟨definedOver_sub_bot,fun t => matStable_iff_le_comap.mpr bot_le⟩)

theorem move_hom (M : MHS n) (C : GL n ℚ) :
    M.IsHom (move M C) (gl (algebraMap ℚ ℂ) C).val :=
  ⟨isRationalPoint_matrix_iff_range.mpr ⟨C.val,rfl⟩,fun _ => le_rfl,fun _ => le_rfl⟩

theorem move_conj {M N : MHS n} {T : GL n ℚ}
    (h : M.IsHom N (gl (algebraMap ℚ ℂ) T).val) (C : GL n ℚ) :
    (move M C).IsHom (move N C) (gl (algebraMap ℚ ℂ) (C * T * C⁻¹)).val := by
  refine ⟨isRationalPoint_matrix_iff_range.mpr ⟨(C*T*C⁻¹).val,rfl⟩,?_,?_⟩
  · rintro i _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
    refine ⟨_,h.map_W i ⟨v,hv,rfl⟩,?_⟩
    simp only [mulVecLin_apply,mulVec_mulVec,← Units.val_mul,← map_mul]
    rw [mul_assoc _ C⁻¹,inv_mul_cancel,mul_one]
  · rintro i _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
    refine ⟨_,h.map_F i ⟨v,hv,rfl⟩,?_⟩
    simp only [mulVecLin_apply,mulVec_mulVec,← Units.val_mul,← map_mul]
    rw [mul_assoc _ C⁻¹,inv_mul_cancel,mul_one]

variable (V : Panel 2 H n) (C : GL n ℚ) (D : GL n H.A)

def arithmetic : ArithmeticSystem 2 H n where
  tr s t p := MulAut.conj (gl (algebraMap ℚ ℚ_[2]) C) (V.tr s t p)
  shift s t e := C * V.shift s t e * C⁻¹
  continuous_tr s t := (continuous_const.mul (V.continuous_tr s t)).mul continuous_const
  tr_trans s t u r p := by rw [V.tr_trans,map_mul]
  tr_sail s t p := by rw [V.tr_sail,map_one]
  tr_dock s t e := by rw [V.tr_dock,MulAut.conj_apply,map_mul,map_mul,map_inv]

def panel : Panel 2 H n where
  toArithmeticSystem := arithmetic V C
  fiber s := move (V.fiber s) C
  weight s t := funext fun i => congrArg (fun S : Submodule ℂ (n → ℂ) =>
    S.map (gl (algebraMap ℚ ℂ) C).val.mulVecLin) (congrFun (V.weight s t) i)
  morph s t e := move_conj (T := V.shift s t e) (V.morph s t e) C
  P s := gl (algebraMap ℚ ℂ) C * V.P s * gl (H.eval s) D
  P_eq s t e := by
    have eq : H.eval t = H.eval s := congrArg Sol.toRingHom e.symm
    change _ = gl (algebraMap ℚ ℂ) (C * V.shift s t e * C⁻¹) * _
    rw [V.P_eq s t e,eq,map_mul,map_mul,map_inv]
    simp [mul_assoc]

def toPanel : V.Map (panel V C D) where
  β := C.val
  ar s t r := by
    let B := gl (algebraMap ℚ ℚ_[2]) C
    change (B * V.tr s t r * B⁻¹).val * B.val = B.val * (V.tr s t r).val
    rw [← Units.val_mul,inv_mul_cancel_right,Units.val_mul]
  morph s := move_hom _ _
  dR := D⁻¹.val
  comm s := by
    change (gl (algebraMap ℚ ℂ) C * V.P s * gl (H.eval s) D).val *
      (gl (H.eval s) D⁻¹).val = (gl (algebraMap ℚ ℂ) C).val * (V.P s).val
    rw [← Units.val_mul,map_inv,mul_inv_cancel_right,Units.val_mul]

theorem sound [HorizontalClosure] (h : V.Sound) : (panel V C D).Sound :=
  Panel.Sound.epi (toPanel V C D) (mulVec_surjective_iff_isUnit.mpr C.isUnit) h

theorem moderate (h : Moderate V.P) : Moderate (panel V C D).P := by
  intro X _ _ _ x hx hs g hg
  exact ((Growth.pair_const _).mul (h x hx hs g hg)).mul (hg.pair D)

theorem flag {d : n → ℤ} (s : H.Mark)
    (h : (V.fiber s).F = push ((V.P s).val * (D.val.map (H.eval s))) (std d)) :
    ((panel V C D).fiber s).F = push ((panel V C D).P s).val (std d) := by
  change push (gl (algebraMap ℚ ℂ) C).val (V.fiber s).F =
    push ((gl (algebraMap ℚ ℂ) C).val * (V.P s).val * (D.val.map (H.eval s))) (std d)
  simp only [h,mul_assoc,push_mul]

end PanelGauge
end JSP1045
#print axioms JSP1045.PanelGauge.sound
#print axioms JSP1045.PanelGauge.moderate
