import JSP1045.PrymDivImageRange
import JSP1045.PrymArcConst

/-! Propagate a full quotient using the common inertia of nearby lifts. -/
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

lemma rank_log_turn {N : Matrix n n ℂ} (nil : IsNilpotent N)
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

lemma rank_image (eq : ∀ s t h, V.P t = GeneralLinearGroup.map η (V.shift s t h) * V.P s)
    (v : Arc b o z x) :
    ((V.tr _ _ v.inertia)⁻¹.val - 1).rank = R.N.rank := by
  have t := v.formula v.once V eq R.faces R.nil
  change V.tr _ _ v.inertia = _ at t
  rw [t,← map_inv,_root_.mul_inv_rev,inv_inv]
  exact rank_log_turn R.nil _ _ (v.turn_mark R.faces R.nil)

theorem carry {y : D.Pt} {N : Matrix n n ℂ} {C : GL n ℂ}
    (eq : ∀ s t h, V.P t = GeneralLinearGroup.map η (V.shift s t h) * V.P s)
    (ep : Function.Surjective R.β.mulVec) (ker : (R.β.map η).mulVecLin.ker = R.N.mulVecLin.range)
    (v : Arc b o z x) (w : Arc b o z y)
    (same : V.tr _ _ v.inertia = V.tr _ _ w.inertia)
    (nil : IsNilpotent N) (lim : FaceLimit b (o.pt y) V.P N C) :
    ∃ (B : Matrix m n ℂ) (W : ImageAt b (o.pt y) V B), Function.Surjective W.β.mulVec ∧
      (W.β.map η).mulVecLin.ker = W.N.mulVecLin.range ∧ R.row v = W.row w := by
  let X : ImageAt b (o.pt y) V (0 : Matrix m n ℂ) :=
    ⟨N,C,0,nil,lim,by rw [Matrix.map_zero _ (map_zero _),Matrix.zero_mul],
      by rw [Matrix.map_zero _ (map_zero _),Matrix.zero_mul]⟩
  let L := lim.mark w.approach
  let Q := R.row v * L⁻¹.val
  have kill : Q.map η * N = 0 := by
    have t := X.common_kill w v R eq same.symm
    unfold Q
    rw [Matrix.map_mul]
    change (R.row v).map η * (GeneralLinearGroup.map η L⁻¹).val * N = 0
    rw [map_inv];exact t
  have onto : Function.Surjective Q.mulVec := by
    intro a
    obtain ⟨b,rfl⟩ := R.onto v ep a
    refine ⟨L.val *ᵥ b,?_⟩
    unfold Q
    rw [mulVec_mulVec,Matrix.mul_assoc,Units.inv_mul,Matrix.mul_one]
  have r : R.N.rank = N.rank := by
    rw [← R.rank_image eq v,same]
    exact X.rank_image eq w
  let W : ImageAt b (o.pt y) V (Q.map η * C.val) := ⟨N,C,Q,nil,lim,kill,rfl⟩
  refine ⟨_,W,onto,?_,?_⟩
  · change (Q.map η).mulVecLin.ker = N.mulVecLin.range
    symm
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [LinearMap.range_le_ker_iff,← Matrix.mulVecLin_mul,kill]
      exact LinearMap.ext fun _ => Matrix.zero_mulVec _
    have h := (R.β.map η).mulVecLin.finrank_range_add_finrank_ker
    have k := (Q.map η).mulVecLin.finrank_range_add_finrank_ker
    rw [ker,LinearMap.range_eq_top.mpr (show Function.Surjective (R.β.map η).mulVecLin from
      (Matrix.surjective_mulVec_map_iff _ η).mpr ep)] at h
    rw [LinearMap.range_eq_top.mpr (show Function.Surjective (Q.map η).mulVecLin from
      (Matrix.surjective_mulVec_map_iff _ η).mpr onto)] at k
    exact r.symm.trans (Nat.add_left_cancel (h.trans k.symm))
  change R.row v = R.row v * L⁻¹.val * L.val
  rw [Matrix.mul_assoc,Units.inv_mul,Matrix.mul_one]

end JSP1045.Prym.Bank.ImageAt
#print axioms JSP1045.Prym.Bank.ImageAt.carry
