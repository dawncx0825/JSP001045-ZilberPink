import JSP1045.PanelGrowth

/-! Recover the inverse estimate from an algebraic determinant line, in
particular from a nondegenerate bilinear comparison. -/
noncomputable section
namespace JSP1045.PanelGrowth
open Matrix OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink.Coefficients

variable {n : Type} [Fintype n] [DecidableEq n] {S : Type} {b : Growth S}

theorem determinant {M : S → Matrix n n ℂ} (h : b.Mat M) :
    b.Bound (fun y => (M y).det) := by
  simp only [Matrix.det_apply']
  exact Growth.sum (fun σ _ => (Growth.const _).mul (Growth.prod fun i _ => h (σ i) i))

theorem adjugate {M : S → Matrix n n ℂ} (h : b.Mat M) :
    b.Mat (fun y => (M y).adjugate) := by
  intro i j
  simp only [adjugate_apply]
  apply determinant
  intro r s
  by_cases e : r = j
  · subst r
    simp only [updateRow_self]
    exact Growth.const _
  · simpa only [updateRow_ne e] using h r s

theorem pair {P : S → GL n ℂ} (h : b.Mat (fun x => (P x).val))
    (d : b.Bound (fun x => (P x).val.det⁻¹)) : b.Pair P := by
  refine ⟨h,fun i j => ?_⟩
  refine (d.mul (adjugate h i j)).congr fun x => ?_
  change (P x).val.det⁻¹ * (P x).val.adjugate i j = (P x)⁻¹.val i j
  rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply,
    smul_eq_mul]

variable {H : Hall} {P : H.Mark → GL n ℂ}

theorem Upper.det_line (h : Upper P) {a : H.A} {c : ℂ}
    (he : ∀ s, (P s).val.det ^ 2 = c * H.eval s a) : Moderate P := by
  let : GeometricPeriods.Tin := GeometricPeriods.Tin.of_prerequisites
  have ha : IsUnit a := by
    apply Ideal.span_singleton_eq_top.mp
    refine Hall.eval_span fun s => ⟨a,rfl,?_⟩
    have hn := pow_ne_zero 2 ((isUnit_iff_isUnit_det _).mp (P s).isUnit).ne_zero
    rw [he] at hn
    exact right_ne_zero_of_mul hn
  intro S _ _ _ x cx sx b hb
  refine pair (h x cx sx b hb) (Growth.Bound.of_sq ?_)
  refine ((hb ha.unit⁻¹.val).mul (Growth.const c⁻¹)).congr fun y => ?_
  have e : H.eval (x y) ha.unit⁻¹.val = (H.eval (x y) a)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul,show ha.unit⁻¹.val * a = 1 from ha.unit.inv_val,map_one]
  rw [Function.comp_apply,inv_pow,he,_root_.mul_inv_rev,e]

theorem Upper.bilinear (h : Upper P) {B : GL n ℂ} {J : Matrix n n H.A} {c : ℂ}
    (he : ∀ s, (P s).valᵀ * B.val * (P s).val = c • J.map (H.eval s)) :
    Moderate P := by
  intro S _ _ _ x cx sx b hb
  refine h.det_line (a := J.det) (c := c ^ Fintype.card n / B.val.det) ?_ x cx sx b hb
  intro s
  have e := congrArg Matrix.det (he s)
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,Matrix.det_smul] at e
  have d : H.eval s J.det = (J.map (H.eval s)).det := (H.eval s).map_det J
  rw [d,div_mul_eq_mul_div,eq_div_iff ((isUnit_iff_isUnit_det _).mp B.isUnit).ne_zero,← e]
  ring

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.Upper.det_line
#print axioms JSP1045.PanelGrowth.Upper.bilinear
