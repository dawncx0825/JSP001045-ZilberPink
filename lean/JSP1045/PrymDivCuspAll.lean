/-
SPDX-License-Identifier: Apache-2.0
The constant marking change is adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/FlagGeneration/LogLattice/GenericTest.lean
Changes for JSP1045. Transport the normalized Tate quotient around a
based cusp and retain the rational change of frame.
-/
import JSP1045.PrymDivNormalize

noncomputable section
set_option maxHeartbeats 185000
namespace JSP1045.Prym.Cusp
open Matrix Filter Topology
open OAI.NumberTheory.Transcendence OAI.AlgebraicGeometry.ZilberPink
open PeriodBounds MarkedSystems Coefficients FlagGeneration.LogLattice LegendreFamily
open FlagGeneration.CurveDetection
open scoped Matrix.Norms.Operator

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {W : Coeff (LegendreFamily.line E).H Ix}
local notation "η" => algebraMap ℚ ℂ

lemma change_sheet (good : W.Good) {a b : ℂ → (LegendreFamily.line E).H.Mark}
    (ca : ∀ᶠ z in high, ContinuousAt a z) (cb : ∀ᶠ z in high, ContinuousAt b z)
    (ea : coord ∘ a =ᶠ[high] q) (eb : coord ∘ b =ᶠ[high] q) :
    ∃ L : GL Ix ℚ, ∀ᶠ z in high, W.P (b z) = GeneralLinearGroup.map η L * W.P (a z) := by
  have r : ∀ᶠ z in high, (LegendreFamily.line E).H.loc (a z) =
      (LegendreFamily.line E).H.loc (b z) := (ea.trans eb.symm).mono fun _ e => loc_of_eq e
  obtain ⟨U,e,-,_,h⟩ := high_open (r.and (ca.and cb))
  have x : ContinuousOn a U := fun z hz => (h z hz).2.1.continuousWithinAt
  have y : ContinuousOn b U := fun z hz => (h z hz).2.2.continuousWithinAt
  obtain ⟨z,hz⟩ := nonempty_of_mem e
  refine ⟨W.shift _ _ (h z hz).1,?_⟩
  filter_upwards [e] with w hw
  rw [good.P_eq _ _ (h w hw).1]
  exact congrArg (fun L => GeneralLinearGroup.map η L * W.P (a w))
    (W.shift_eq ⟨_,x.domRestrict⟩ ⟨_,y.domRestrict⟩ (fun t => (h _ t.prop).1) ⟨_,hw⟩ ⟨_,hz⟩)

theorem Normalized.all (h : Normalized W) (good : W.Good)
    {b : ℂ → (LegendreFamily.line E).H.Mark} {T : GL Ix ℂ}
    (mb : Meridian W.toArithmeticSystem b T) (eb : coord ∘ b =ᶠ[high] q) :
    ∃ (C : GL Ix ℂ) (G : ℂ → Sq) (β : Matrix Unit Ix ℚ),
      Comparison T C (W.P ∘ b) G ∧ β.map η * (T.val-1) = 0 ∧
      β.map η * C.val = tatePeriod • row := by
  obtain ⟨a,A,C,G,β,ma,ea,c,hb,hw⟩ := h
  obtain ⟨L,e⟩ := change_sheet good ma.cont mb.cont ea eb
  let B := GeneralLinearGroup.map η L
  have eq : T * B = B * A := by
    obtain ⟨z,⟨e1,h1⟩,⟨e2,h2⟩,v,w⟩ :=
      (ma.period.and (mb.period.and (e.and (high_step.eventually e)))).exists
    refine mul_right_cancel (b := W.P (a z)) ?_
    have ha : W.P (a (z+1)) = A * W.P (a z) := by rw [good.P_eq _ _ e1,h1]
    have ht : W.P (b (z+1)) = T * W.P (b z) := by rw [good.P_eq _ _ e2,h2]
    rw [mul_assoc,mul_assoc,← ha]
    exact (congrArg (T * ·) v.symm).trans (ht.symm.trans w)
  have p : (T.val-1) * B.val = B.val * (A.val-1) := by
    rw [sub_mul,mul_sub,one_mul,mul_one,← Units.val_mul,eq,Units.val_mul]
  have q : (B⁻¹).val * (T.val-1) = (A.val-1) * (B⁻¹).val := by
    apply B.mul_left_inj.mp
    rw [mul_assoc,p,← mul_assoc,Units.inv_mul,one_mul,mul_assoc,Units.inv_mul,mul_one]
  have rb : (β * (L⁻¹).val).map η = β.map η * (B⁻¹).val := by
    rw [Matrix.map_mul]
    have k : (B⁻¹).val = (L⁻¹).val.map η := by
      unfold B
      rw [← map_inv]
      rfl
    rw [k]
  refine ⟨B*C,G,β * (L⁻¹).val,⟨c.zero,c.regular,?_,?_⟩,?_,?_⟩
  · filter_upwards [e,c.raw] with z ez hz
    dsimp only [Function.comp_apply] at hz ⊢
    rw [ez,Units.val_mul,hz,Units.val_mul,← mul_assoc,← mul_assoc]
  · rw [Units.val_mul,← mul_assoc,p,mul_assoc,c.relation,mul_assoc]
  · rw [rb,Matrix.mul_assoc,q,← Matrix.mul_assoc,hb,Matrix.zero_mul]
  · rw [rb,Units.val_mul,Matrix.mul_assoc,← mul_assoc (B⁻¹).val,Units.inv_mul,one_mul,hw]

end JSP1045.Prym.Cusp
#print axioms JSP1045.Prym.Cusp.Normalized.all
