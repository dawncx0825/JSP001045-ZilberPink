import JSP1045.PrymFaceHodge
import JSP1045.PrymHighLimit
import JSP1045.PrymUniformMatch

/-! One logarithm in the global marking. Its matrix agrees by
conjugation with every rationally marked nilpotent limit. -/
noncomputable section
set_option maxHeartbeats 330000
namespace JSP1045.Prym.Disk
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients HodgeMetric Transport
open Lattice.Chart Coordinates Filter _root_.Topology Set
open scoped Matrix.Norms.Elementwise
variable {n : Type} [DecidableEq n] [Fintype n]
    {N : Matrix n n ℂ} {U T C : GL n ℂ}

lemma turn_log (nil : IsNilpotent N) (t : U * T = waveUnit N 1 * U) :
    nilLog T = U⁻¹.val * N * U.val := by
  have e : waveUnit N 1 = nilExp N := by
    apply Units.ext
    change NormedSpace.exp ((1 : ℂ) • N) = _
    rw [one_smul]
    exact (Grid.exp_of_pow_zero ℚ (isNilpotent_iff_pow_card.mp nil)).trans
      (nilExp_val_sum nil).symm
  let f : Matrix n n ℂ ≃ₐ[ℂ] Matrix n n ℂ :=
    MulSemiringAction.toAlgEquiv _ _ (ConjAct.toConjAct U⁻¹)
  have h : nilLog (U⁻¹ * nilExp N * (U⁻¹)⁻¹) =
      U⁻¹.val * nilLog (nilExp N) * (U⁻¹)⁻¹.val :=
    (map_nilLog f.toAlgHom.toRingHom (nilExp N)).symm
  rw [inv_inv,nilLog_nilExp nil,mul_assoc,← e,← t,inv_mul_cancel_left] at h
  exact h

lemma transport_wave (nil : IsNilpotent N) (t : U * T = waveUnit N 1 * U) :
    IsNilpotent (nilLog T) ∧ NormedSpace.exp (nilLog T) = T.val ∧
    ∀ z, U⁻¹ * waveUnit N z * U = waveUnit (nilLog T) z := by
  have a (z) : U⁻¹ * waveUnit N z * U = waveUnit (nilLog T) z := by
    apply Units.ext
    change U⁻¹.val * wave N z * U.val = wave (nilLog T) z
    rw [turn_log nil t,wave,wave,← Matrix.exp_units_conj',Matrix.mul_smul,Matrix.smul_mul]
  refine ⟨?_,?_,a⟩
  · let f : Matrix n n ℂ ≃ₐ[ℂ] Matrix n n ℂ :=
      MulSemiringAction.toAlgEquiv _ _ (ConjAct.toConjAct U⁻¹)
    rw [turn_log nil t]
    have h : IsNilpotent (U⁻¹.val * N * (U⁻¹)⁻¹.val) := nil.map f.toAlgHom.toRingHom
    simpa only [inv_inv] using h
  have h := a 1
  rw [mul_assoc,← t,inv_mul_cancel_left] at h
  have k := congrArg Units.val h.symm
  change wave (nilLog T) 1 = _ at k
  rwa [wave,one_smul] at k

lemma turn_of_high {P : ℂ → GL n ℂ} (nil : IsNilpotent N)
    (period : ∀ᶠ z in Jacobi.high, P (z+1) = T * P z)
    (lim : Tendsto (fun z => waveUnit N (-z) * U * P z) Jacobi.high (𝓝 C)) :
    U * T = waveUnit N 1 * U := by
  have ev : Tendsto (fun z : ℂ => z+1) Jacobi.high Jacobi.high := by
    rw [Jacobi.high,tendsto_comap_iff]
    simpa only [Function.comp_def,Complex.add_im,Complex.one_im,add_zero] using
      (tendsto_comap : Tendsto Complex.im (comap Complex.im atTop) atTop)
  apply frame_unique nil (P := P) (z := fun z => z + 1) (l := Jacobi.high) (C := C)
  · apply (lim.comp ev).congr'
    filter_upwards [period] with z hz
    simp only [Function.comp_apply,hz,mul_assoc]
  apply lim.congr
  intro z
  have j : waveUnit N (-(z + 1)) * waveUnit N 1 = waveUnit N (-z) := by
    apply Units.ext
    change wave N _ * wave N _ = wave N _
    rw [← wave_add,neg_add_rev,add_right_comm,neg_add_cancel,zero_add]
  rw [← mul_assoc _ (waveUnit N 1),j]

end JSP1045.Prym.Disk
#print axioms JSP1045.Prym.Disk.turn_of_high
#print axioms JSP1045.Prym.Disk.transport_wave
