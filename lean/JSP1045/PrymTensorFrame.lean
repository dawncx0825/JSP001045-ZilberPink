import JSP1045.PrymModelOpen

/-! In the tensor coefficient the change is made only on the varying
minus factor. The grade shift and Tate period are kept explicitly. -/
noncomputable section
set_option maxHeartbeats 210000
namespace JSP1045.Prym
open Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Coefficients Jacobi
open MumfordTate.Spec Lattice.Chart
open scoped Kronecker

variable {S T : Hall} {α : Type} [Fintype α] {n m : Type}
    [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

lemma tensor_grade {V : Coeff T n} (W : Coeff T m) {D : GL n T.A}
    (h : ShiftGE V.grade V.grade 0 D.val) :
    ShiftGE (V.tensor W).plus.grade (V.tensor W).plus.grade 0
      (glTens (D,(1 : GL m T.A))).val := by
  rintro ⟨i,x⟩ ⟨j,y⟩ e
  change V.grade i + W.grade x - 1 - (V.grade j + W.grade y - 1) < 0 at e
  change D.val i j * (1 : Matrix m m T.A) x y = 0
  by_cases a : x = y
  · subst y
    rw [h (by omega : V.grade i - V.grade j < 0),zero_mul]
  rw [Matrix.one_apply_ne a,mul_zero]

lemma tensor_value (V : Coeff T n) (W : Coeff T m) (D : GL n T.A) (x : T.Mark) :
    (((V.tensor W).plus.basisChange (glTens (D,(1 : GL m T.A)))).P x).val =
      tatePeriod⁻¹ • (((V.basisChange D).P x).val ⊗ₖ (W.P x).val) := by
  rw [Coeff.basisChange_P,map_glTens,map_one,Units.val_mul,Coeff.plus_P_val,
    Matrix.smul_mul, Coeff.tensor_P, glTens_val, glTens_val, Coeff.basisChange_P,Units.val_mul]
  simp only [Units.val_one,← mul_kronecker_mul,mul_one]

namespace LogChange
variable {B : FreeBase (hallChart S) α} {V : Coeff B.star.U.H n}
    {M : Model B.toCurveInduction V} (L : LogChange B V M)

theorem tensor_frame (W : Coeff B.star.U.H m) (f : Pass T L.C.star.U.H) :
    ∃ D : GL (n × m) T.A,
      ShiftGE (V.tensor W).plus.grade (V.tensor W).plus.grade 0 D.val ∧
      ∀ x, (((((V.tensor W).plus.pull L.a).pull f).basisChange D).P x).val =
        tatePeriod⁻¹ • (M.period (L.a.lift (f.lift x)) ⊗ₖ (W.P (L.a.lift (f.lift x))).val) := by
  obtain ⟨D,h,e⟩ := L.frame f
  refine ⟨glTens (D,(1 : GL m T.A)),?_,fun x => ?_⟩
  · exact tensor_grade (V := (V.pull L.a).pull f) ((W.pull L.a).pull f) h
  have r := tensor_value ((V.pull L.a).pull f) ((W.pull L.a).pull f) D x
  rw [e] at r
  exact r

end LogChange
end JSP1045.Prym
#print axioms JSP1045.Prym.LogChange.tensor_frame
