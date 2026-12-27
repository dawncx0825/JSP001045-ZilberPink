import JSP1045.PrymHighPath
import JSP1045.PrymFanRadial

/-! A path detecting failure of a limit at the cusp can stay inside
any prescribed half plane, however narrow the associated disk. -/
noncomputable section
set_option maxHeartbeats 310000
namespace JSP1045.Prym.Fan
open Filter _root_.Topology Set
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open scoped unitInterval
local notation "tail" => 𝓝[>] (0:I)

theorem detect {P : ℂ → Prop} (bad : ¬ ∀ᶠ z in Jacobi.high, P z) (r : ℝ) :
    ∃ z : I → ℂ, ContinuousOn z (Ioi 0) ∧ Tendsto z tail Jacobi.high ∧
      (∀ i, 0 < i → r < (z i).im) ∧ ∃ᶠ i in tail, ¬P (z i) := by
  rw [Jacobi.high_iff] at bad
  push Not at bad
  choose x e a using fun n : ℕ => bad (r + n)
  have gt (n : ℕ) : (n : ℝ) < (x n).im - r := by linarith [e n]
  have l : Tendsto (fun n => (x n).im - r) atTop atTop :=
    tendsto_atTop_mono (fun n => (gt n).le) tendsto_natCast_atTop_atTop
  have p (n) : 0 < (x n).im - r := (Nat.cast_nonneg n).trans_lt (gt n)
  obtain ⟨v,m,g,k⟩ := exists_seq_strictAnti_tendsto' (show (0:I) < 1 from zero_lt_one)
  obtain ⟨d,c,h⟩ := interpolate_free m (fun n => (g n).1) k (fun n => (x n).re)
  obtain ⟨b,b0,q,bp⟩ := interpolate_pos m (fun n => (g n).1) k
    ((tendsto_inv_atTop_nhdsGT_zero.comp l).mono_right nhdsWithin_le_nhds) (fun n => inv_pos.mpr (p n))
  let z (i : I) : ℂ := (d i : ℂ) + ((r + (b i)⁻¹ : ℝ) : ℂ) * Complex.I
  have im (i) : (z i).im = r + (b i)⁻¹ := by simp [z]
  have bl : Tendsto b tail (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,eventually_mem_nhdsWithin.mono fun i hi => bp i hi⟩
    rw [← b0];exact b.continuous.continuousWithinAt
  refine ⟨z,?_,?_,fun i hi => by rw [im];exact lt_add_of_pos_right _ (inv_pos.mpr (bp i hi)),?_⟩
  · have ci := (b.continuous.continuousOn (s := Ioi 0)).inv₀ (fun i hi => (bp i hi).ne')
    exact (Complex.continuous_ofReal.comp_continuousOn c).add
      ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.add ci)).mul continuousOn_const)
  · rw [Jacobi.high,tendsto_comap_iff]
    exact (tendsto_atTop_add_const_left _ r (tendsto_inv_nhdsGT_zero.comp bl)).congr
      (fun i => (im i).symm)
  have vs : Tendsto v atTop tail := tendsto_nhdsWithin_iff.mpr
    ⟨k,Eventually.of_forall fun n => (g n).1⟩
  intro ev
  obtain ⟨n,t⟩ := (vs.eventually ev).exists
  have eq : z (v n) = x n := by
    unfold z
    simp only [h,q,Function.comp_apply,inv_inv]
    rw [show r + ((x n).im - r) = (x n).im by ring,Complex.re_add_im]
  change ¬¬ P (z (v n)) at t
  rw [eq] at t
  exact t (a n)
end JSP1045.Prym.Fan
#print axioms JSP1045.Prym.Fan.detect
