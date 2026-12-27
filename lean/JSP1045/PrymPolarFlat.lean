import JSP1045.PrymPolarCommon
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.Glow

/-! Invariance under all changes of lift follows on the open where
the common denominator is invertible. -/
noncomputable section
namespace JSP1045.Prym.Polar
open Matrix OAI.NumberTheory.Transcendence MumfordTate.Spec.View Groups
  PeriodBounds.MarkedSystems

variable {p : ℕ} [Fact p.Prime] {H K : Hall}
  {n : Type} [DecidableEq n] [Fintype n] {V : Panel p H n}
  {i : ℤ} {B : Matrix n n ℚ} {b : Matrix n n H.A} {d : H.A}

lemma congruence {b : Matrix n n H.A}
    (e : ∀ x, b.map (H.eval x) = pairing V i B x)
    (x y : H.Mark) (h : H.loc x = H.loc y) :
    let g := (V.shift x y h).val.map (algebraMap ℚ ℂ)
    gᴴ * B.map (algebraMap ℚ ℂ) * g = B.map (algebraMap ℚ ℂ) := by
  let g := (V.shift x y h).val.map (algebraMap ℚ ℂ)
  have rat : IsRationalPoint ℚ g := isRationalPoint_matrix_iff_range.mpr ⟨_,rfl⟩
  have a : pairing V i B y = pairing V i B x := by
    rw [← e,← e,Hall.eval,Hall.eval,h]
  unfold pairing at a
  rw [V.P_eq x y h,Units.val_mul,transpose_mul] at a
  dsimp only
  rw [rat.conjTranspose_eq]
  apply (isUnit_transpose _ |>.mpr (V.P x).isUnit).mul_left_cancel
  apply (V.P x).isUnit.mul_right_cancel
  apply smul_right_injective _ (tatePeriodUnit ^ (-i)).ne_zero
  simp only [Matrix.mul_assoc] at a ⊢
  exact a

lemma glow (pureW : ∀ x r, (V.fiber x).W r = if i ≤ r then ⊤ else ⊥)
    (e : ∀ x, b.map (H.eval x) = pairing V i B x) (pp : ∀ x, Preserves V i B x) :
    V.toHodgeSystem.Glow i (B.map (algebraMap ℚ ℂ)) where
  fiber x := by
    have m := (V.fiber x).sys_hasMHS
    refine ⟨m.isMHS,?_,pp x⟩
    apply RSys.pureWeight_of_W
    · rw [m.W_eq,pureW,ite_eq_right (by omega)]
    · rw [m.W_eq,pureW,ite_eq_left le_rfl]
  isom := congruence e

theorem normalized (e : ∀ x, Equation V i B d b x) (f : Pass K H) (u : IsUnit (f.ψ d)) :
    ∃ J : Matrix n n K.A, ∀ x, J.map (K.eval x) = pairing (V.pull f) i B x := by
  refine ⟨(u.unit⁻¹).val • b.map f.ψ,fun x => ?_⟩
  have eq : ((u.unit⁻¹).val • b.map f.ψ).map (K.eval x) =
      K.eval x (u.unit⁻¹).val • (b.map f.ψ).map (K.eval x) := by
    ext
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
  rw [eq,f.eval_matrix,e,f.eval_lift, RingHom.comp_apply, smul_smul, ← map_mul,
    show (u.unit⁻¹).val * f.ψ d = 1 from u.unit.inv_val,map_one,one_smul]
  rfl

end JSP1045.Prym.Polar
#print axioms JSP1045.Prym.Polar.glow
#print axioms JSP1045.Prym.Polar.normalized
