import OAI.NumberTheory.Transcendence.Shared.Rank
import JSP1045.PrymDivClockRows
import JSP1045.PrymArcInertia

/-! The kernel of the rational limiting projection on a dyadic marked
arc is exactly the image of inverse inertia minus one. -/
noncomputable section
set_option maxHeartbeats 320000
namespace JSP1045.Prym.Bank.ImageAt
open Matrix Module OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart FlagGeneration.CurveDetection
open scoped Matrix.Norms.Elementwise
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]
variable {n m : Type} [DecidableEq n] [Fintype n] [Fintype m]

private lemma rank_turn {N : Matrix n n ℂ} (nil : IsNilpotent N)
    (A B : GL n ℚ)
    (e : GeneralLinearGroup.map η B = waveUnit N 1 * GeneralLinearGroup.map η A) :
    ((A⁻¹ * B).val.map ρ - 1).rank = N.rank := by
  let F := GeneralLinearGroup.map η A
  let M := (A⁻¹ * B).val - 1
  have u : F.val * M.map η = (NormedSpace.exp N - 1) * F.val := by
    unfold M
    rw [← RingHom.mapMatrix_apply,map_sub,map_one]
    change F.val * ((GeneralLinearGroup.map η (A⁻¹ * B)).val - 1) = _
    rw [map_mul,map_inv,e]
    change F.val * ((F⁻¹ * (waveUnit N 1 * F)).val - 1) = _
    have ew : (waveUnit N 1).val = NormedSpace.exp N := by
      change wave N 1 = _
      rw [wave,one_smul]
    rw [Matrix.mul_sub,Matrix.mul_one,← Units.val_mul,mul_inv_cancel_left,Units.val_mul,
      ew,Matrix.sub_mul,Matrix.one_mul]
  have l := (isUnit_iff_isUnit_det _).mp F.isUnit
  obtain ⟨W,hw,_,w⟩ := exp_factor nil
  have j : M.map ρ = (A⁻¹ * B).val.map ρ - 1 := by
    unfold M
    rw [← RingHom.mapMatrix_apply,map_sub,map_one]
    rfl
  rw [← j,rank_map,← rank_map M η,← rank_mul_eq_right_of_isUnit_det _ _ l,u,
    rank_mul_eq_left_of_isUnit_det _ _ l,w,
    rank_mul_eq_left_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp hw)]

variable [Current] {S D : Hall} {b : CurveInduction S} {o : Hom D b.Y.H}
    {z : o.ψ b.t = 0} {x : D.Pt} {V : Coeff (H b) n}
    {A : Matrix m n ℂ} (R : ImageAt b (o.pt x) V A)

theorem inertia_fix (eq : ∀ s t h, V.P t = GeneralLinearGroup.map η (V.shift s t h) * V.P s)
    (v : Arc b o z x) :
    (R.row v).map ρ * (V.tr _ _ v.inertia).val = (R.row v).map ρ := by
  have k : R.row v.once = R.row v := R.unique v.once _ (R.cmp v)
  have t := R.swap eq v v.once
  rw [k] at t
  exact t

theorem inertia_range (eq : ∀ s t h, V.P t = GeneralLinearGroup.map η (V.shift s t h) * V.P s)
    (ker : (R.β.map η).mulVecLin.ker = R.N.mulVecLin.range)
    (v : Arc b o z x) :
    ((R.row v).map ρ).mulVecLin.ker = ((V.tr _ _ v.inertia)⁻¹.val - 1).mulVecLin.range := by
  let L := R.faces.mark v.approach
  let M := R.faces.mark v.once.approach
  have t : V.tr _ _ v.inertia = GeneralLinearGroup.map ρ (M⁻¹ * L) :=
    v.formula v.once V eq R.faces R.nil
  have inv : (V.tr _ _ v.inertia)⁻¹.val = (L⁻¹ * M).val.map ρ := by
    rw [t,← map_inv,_root_.mul_inv_rev,inv_inv]
    rfl
  have he := R.inertia_fix eq v
  symm
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [LinearMap.range_le_ker_iff,← Matrix.mulVecLin_mul]
    rw [Matrix.mul_sub,Matrix.mul_one,← he,Matrix.mul_assoc,Units.mul_inv,
      Matrix.mul_one,he,sub_self]
    exact LinearMap.ext fun _ => Matrix.zero_mulVec _
  have s := (R.β.map η).mulVecLin.finrank_range_add_finrank_ker
  have k := ((R.row v).map ρ).mulVecLin.finrank_range_add_finrank_ker
  rw [ker,Module.finrank_pi] at s
  rw [Module.finrank_pi] at k
  change (R.β.map η).rank + R.N.rank = _ at s
  change ((R.row v).map ρ).rank + _ = _ at k
  change ((V.tr _ _ v.inertia)⁻¹.val - 1).rank = _
  rw [inv,rank_turn R.nil L M (v.turn_mark R.faces R.nil)]
  rw [rank_map] at s k
  rw [row,rank_mul_eq_left_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp L.isUnit)] at k
  exact Nat.add_left_cancel (s.trans k.symm)

end JSP1045.Prym.Bank.ImageAt
#print axioms JSP1045.Prym.Bank.ImageAt.inertia_range
