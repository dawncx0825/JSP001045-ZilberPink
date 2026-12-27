import JSP1045.PrymDivClockRows
import JSP1045.PrymDivClockBasis
import OAI.NumberTheory.Transcendence.Shared.Rank

/-! A length-two clock block at every mark. The inverse inertia matrix is
read in a rational basis before passing to the dyadic coefficients. -/
noncomputable section
set_option maxHeartbeats 300000
namespace JSP1045.Prym.Cusp
open Matrix Function OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart LegendreFamily FlagGeneration.CurveDetection
open scoped Matrix.Norms.Elementwise
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]

private lemma wave_val {N : Matrix Ix Ix ℂ} (nil : N^2 = 0) :
    (waveUnit N 1).val = 1 + N := by
  change wave N 1 = _
  rw [wave,one_smul,Grid.exp_of_pow_zero ℂ nil]
  simp [Finset.sum_range_succ]

private lemma rational_block {N : Matrix Ix Ix ℂ} (nil : N^2 = 0) (nz : N ≠ 0)
    (A B : GL Ix ℚ)
    (e : GeneralLinearGroup.map η B = waveUnit N 1 * GeneralLinearGroup.map η A) :
    let M := (A⁻¹ * B).val.map ρ - 1
    M ≠ 0 ∧ M * M = 0 := by
  let F := GeneralLinearGroup.map η A
  let U := (A⁻¹ * B).val - 1
  have u : F.val * U.map η = N * F.val := by
    unfold U
    rw [← RingHom.mapMatrix_apply, map_sub,map_one]
    change F.val * ((GeneralLinearGroup.map η (A⁻¹ * B)).val - 1) = _
    rw [map_mul,map_inv,e]
    change F.val * ((F⁻¹ * (waveUnit N 1 * F)).val - 1) = _
    rw [Matrix.mul_sub,Matrix.mul_one,← Units.val_mul,mul_inv_cancel_left,Units.val_mul,
      wave_val nil,Matrix.add_mul,Matrix.one_mul,add_sub_cancel_left]
  have n : U ≠ 0 := by
    intro h
    rw [h,← RingHom.mapMatrix_apply,map_zero,Matrix.mul_zero] at u
    have k := congrArg (fun V => V * (F⁻¹).val) u
    rw [Matrix.zero_mul,Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one] at k
    exact nz k.symm
  have sq : U * U = 0 := by
    apply Matrix.map_injective (algebraMap ℚ ℂ).injective
    change (U * U).map η = (0 : Matrix Ix Ix ℚ).map η
    rw [← RingHom.mapMatrix_apply,← RingHom.mapMatrix_apply,map_mul,map_zero]
    change U.map η * U.map η = 0
    have s : F.val * (U.map η * U.map η) = 0 := by
      rw [← Matrix.mul_assoc,u,Matrix.mul_assoc,u,← Matrix.mul_assoc,← pow_two,nil,Matrix.zero_mul]
    rw [← Matrix.one_mul (U.map η * U.map η),← Units.inv_mul F,Matrix.mul_assoc,s,Matrix.mul_zero]
  have ne : U.map ρ ≠ (0 : Matrix Ix Ix ℚ).map ρ :=
    (Matrix.map_injective (algebraMap ℚ ℚ_[2]).injective).ne n
  have t := congrArg (fun M : Matrix Ix Ix ℚ => M.map ρ) sq
  let f : Matrix Ix Ix ℚ →+* Matrix Ix Ix ℚ_[2] := (algebraMap ℚ ℚ_[2]).mapMatrix
  change f U ≠ f 0 at ne
  change f (U * U) = f 0 at t
  unfold U at ne t
  simp only [map_sub,map_mul,map_one,map_zero] at ne t
  exact ⟨ne,t⟩

variable [Current] {S D : Hall} {b : CurveInduction S} {o : Hom D b.Y.H}
    {z : o.ψ b.t = 0} {x : D.Pt} {V : Coeff (H b) Ix}

theorem residue_block (Vg : V.Good)
    (R : Bank.ImageAt b (o.pt x) V (tatePeriod • row))
    (epi : Surjective R.β.mulVec) (nz : R.N ≠ 0) (nil : R.N^2 = 0)
    (a : Bank.Arc b o z x) :
    let M := (V.tr _ _ a.inertia)⁻¹.val - 1
    M * M = 0 ∧ Nonempty (Boundary.Block M ((R.row a).map ρ)) := by
  let A := R.faces.mark a.approach
  let B := R.faces.mark a.once.approach
  have t : V.tr _ _ a.inertia = GeneralLinearGroup.map ρ (B⁻¹ * A) :=
    a.formula a.once V Vg.P_eq R.faces R.nil
  have inv : (V.tr _ _ a.inertia)⁻¹.val = (A⁻¹ * B).val.map ρ := by
    rw [t,← map_inv,_root_.mul_inv_rev,inv_inv]
    rfl
  obtain ⟨ne,sq⟩ := rational_block nil nz A B (a.turn_mark R.faces R.nil)
  have kill : (R.row a).map ρ * ((A⁻¹ * B).val.map ρ - 1) = 0 := by
    rw [← inv,Matrix.mul_sub,Matrix.mul_one,← R.row_inertia Vg a,Matrix.mul_assoc,
      Units.mul_inv,Matrix.mul_one,R.row_inertia Vg a,sub_self]
  dsimp only
  rw [inv]
  exact ⟨sq,Boundary.block_exists ne sq kill
    ((Matrix.surjective_mulVec_map_iff _ ρ).mpr (R.onto a epi))⟩

end JSP1045.Prym.Cusp
#print axioms JSP1045.Prym.Cusp.residue_block
