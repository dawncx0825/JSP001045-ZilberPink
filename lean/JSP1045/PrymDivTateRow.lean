import JSP1045.PrymDivNormalize

/-! Exact rational and de Rham rows of the Tate quotient in the
normalized Legendre frame. The invariant row has an ordinary limit. -/
noncomputable section
namespace JSP1045.Prym.Cusp
open Matrix Filter Topology
open OAI.NumberTheory.Transcendence OAI.AlgebraicGeometry.ZilberPink
open PeriodBounds MarkedSystems Coefficients LegendreFamily
open scoped Matrix.Norms.Operator
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]

def dRow (H : Hall) : Matrix Unit Ix H.A :=
  Matrix.of (fun _ => ![1,algebraMap ℚ H.A (1/3)])

lemma dRow_eval (H : Hall) (s : H.Mark) : (dRow H).map (H.eval s) = row := by
  have e : (H.eval s).comp (algebraMap ℚ H.A) = η := Subsingleton.elim ..
  ext i j
  revert j
  rw [Fin.forall_fin_two]
  have u : η (1/3) = 1/3 := by norm_num
  exact ⟨map_one (H.eval s),(DFunLike.congr_fun e (1/3)).trans u⟩

lemma tate_row (H : Hall) (s : H.Mark) :
    ((Panel.tate 2 H (-1)).P s).val * (dRow H).map (H.eval s) = tatePeriod • row := by
  rw [dRow_eval,Panel.tate,Panel.powers_P,neg_neg,zpow_one,scalar_val,
    Matrix.smul_mul,Matrix.one_mul]
  rfl

variable {T : GL Ix ℚ} {C : GL Ix ℂ} {P : ℂ → GL Ix ℂ} {G : ℂ → Sq}
    {β : Matrix Unit Ix ℚ}
    (c : Comparison (GeneralLinearGroup.map η T) C P G)
    (hb : β.map η * ((GeneralLinearGroup.map η T).val-1) = 0)
    (hw : β.map η * C.val = tatePeriod • row)

include hw in
lemma row_surjective : Function.Surjective β.mulVec := by
  obtain ⟨i,hi⟩ : ∃ i, β () i ≠ 0 := by
    by_contra! h
    have z : β = 0 := Matrix.ext fun _ j => h j
    have hz : (0 : Matrix Unit Ix ℚ).map η = 0 := by ext; simp
    rw [z,hz,Matrix.zero_mul] at hw
    exact (smul_ne_zero tatePeriodUnit.ne_zero row_nonzero) hw.symm
  intro x
  refine ⟨(x () / β () i) • Pi.single i (1:ℚ),?_⟩
  rw [mulVec_smul,mulVec_single_one]
  funext j
  cases j
  exact div_mul_cancel₀ _ hi

include c hb hw in
theorem row_data :
    β.map ρ ≠ 0 ∧ T.val.map ρ ≠ 1 ∧ β.map ρ * T.val.map ρ = β.map ρ ∧
    Tendsto (fun z => β.map η * (P z).val) high (𝓝 (tatePeriod • row)) := by
  have bm : β.map η * T.val.map η = β.map η := by
    rw [Matrix.mul_sub,Matrix.mul_one,sub_eq_zero] at hb
    exact hb
  have br : β * T.val = β := by
    apply Matrix.map_injective (η).injective
    dsimp only
    rw [Matrix.map_mul,bm]
  refine ⟨?_,?_,by rw [← Matrix.map_mul,br],?_⟩
  · intro e
    have z : β = 0 := Matrix.map_injective (ρ).injective (e.trans (by ext; simp))
    rw [z] at hw
    obtain ⟨x,h⟩ := row_surjective hw (fun _ => 1)
    exact (zero_ne_one : (0 : ℚ) ≠ 1) (by simpa using congrFun h ())
  · intro e
    have z : T.val = 1 := Matrix.map_injective (ρ).injective (e.trans (by ext; simp [Matrix.one_apply]))
    apply c.nontrivial
    change T.val.map η = 1
    rw [z]
    ext
    simp [Matrix.one_apply]
  · rw [← hw]
    have h : Continuous (fun X : Sq => β.map η * X) := continuous_const.matrix_mul continuous_id
    refine ((h.tendsto _).comp c.limit).congr fun z => ?_
    dsimp only [Function.comp_apply]
    rw [← Matrix.mul_assoc,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,hb,smul_zero,sub_zero]

end JSP1045.Prym.Cusp
#print axioms JSP1045.Prym.Cusp.row_data
#print axioms JSP1045.Prym.Cusp.tate_row
