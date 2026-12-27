import JSP1045.PinkThetaDetect

/-! Pull every reduced theta sample back to an entry of a single grid,
with a scalar independent of the homology argument. -/
noncomputable section
namespace JSP1045.Jacobi
open Matrix OAI.NumberTheory.Transcendence Exponential.Siegel ThetaSpace
open scoped Matrix.Norms.Elementwise
variable {g : ℕ} {τ : Mat g} {P : Gamma g} [BasisBounds.{0}] (G : Grid g)

theorem back_sample (h : IsSiegel τ) (r : Good τ P) {u : Vect g} (l : Level G.L u) :
    ∃ i : G.I, ∃ c : ℂ, c ≠ 0 ∧ ∀ w,
      thetaF i.val.vec τ (P.mx ℂ *ᵥ w) = c * thetaF u (P.act τ) w := by
  obtain ⟨s,hs,hh⟩ := r G.L G.even
  have sn : s ≠ 0 := by
    intro e
    have t := (P.siegel h).ht_pos
    simp [hs,e] at t
  obtain ⟨_,⟨d,ld,t,ht,rfl⟩,e⟩ := hh _ (Level.zero.family)
  have tn : t ≠ 0 := by
    intro e
    have ln := G.level_ne
    rw [e,zero_pow (by positivity)] at ht
    exact zero_ne_one ht
  let v := u - d
  let y := P.mx ℂ *ᵥ v
  obtain ⟨i,m,hm⟩ := G.full ((level_sub l ld).mx P)
  let a := expi (fstV y ⬝ᵥ sndV y)
  let b := expi (fstV v ⬝ᵥ (sndV v + sndV d + sndV d))
  let k := expi (fstV i.val.vec ⬝ᵥ (iv ℂ (sndV m) + iv ℂ (sndV m)))
  have an : a ≠ 0 := Complex.exp_ne_zero _
  have bn : b ≠ 0 := Complex.exp_ne_zero _
  have kn : k ≠ 0 := Complex.exp_ne_zero _
  refine ⟨i,a * s * t / (k * b),div_ne_zero (mul_ne_zero (mul_ne_zero an sn) tn)
    (mul_ne_zero kn bn),fun w => ?_⟩
  have A := thetaF_shift h.1 0 y (P.mx ℂ *ᵥ w)
  rw [zero_add,sndV_zero,add_zero,add_zero,show y = P.mx ℂ *ᵥ v from rfl,
    P.pair_mx,← mulVec_add,e] at A
  have B := thetaF_shift (P.siegel h).1 d v w
  rw [show d + v = u by unfold v; abel] at B
  have C : thetaF y τ (P.mx ℂ *ᵥ w) = k * thetaF i.val.vec τ (P.mx ℂ *ᵥ w) := by
    rw [show y = _ from hm,thetaF_shift_int]
  change thetaF y τ (P.mx ℂ *ᵥ w) = a * _ * (s * (t * _)) at A
  rw [C] at A
  rw [B,← mul_right_inj' kn,A]
  field_simp <;> rfl

end JSP1045.Jacobi
#print axioms JSP1045.Jacobi.back_sample
