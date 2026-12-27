import JSP1045.PrymDivLegendreCusp
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Meridian

/-! A rational invariant row. The regularized comparison carries it
to a multiple of the explicit algebraic residue quotient (1,1/3). -/
noncomputable section
set_option maxHeartbeats 140000
namespace JSP1045.Prym.Cusp
open Matrix Filter Topology
open OAI.NumberTheory.Transcendence OAI.AlgebraicGeometry.ZilberPink
open PeriodBounds MarkedSystems Coefficients FlagGeneration.LogLattice LegendreFamily
open FlagGeneration.CurveDetection
open scoped Matrix.Norms.Operator

local notation "η" => algebraMap ℚ ℂ

def row : Matrix Unit Ix ℂ := Matrix.of (fun _ => ![1,1/3])

lemma row_nonzero : row ≠ 0 :=
  fun h => one_ne_zero (congrArg (fun A => A () 0) h : (1 : ℂ) = 0)

lemma annihilator {X : Sq} (h : X * N = 0) (i : Ix) : X i 1 = X i 0 / 3 := by
  rw [N,Matrix.mul_smul] at h
  have hz := (smul_eq_zero.mp h).resolve_left tau_ne
  rw [residue_zero,mul_neg,neg_eq_zero] at hz
  have e := congrArg (fun m => m i 0) hz
  simp [Matrix.mul_apply,num,Fin.sum_univ_two] at e
  linear_combination -e

lemma Comparison.row_exists {T C : GL Ix ℂ} {P : ℂ → GL Ix ℂ} {G : ℂ → Sq}
    (c : Comparison T C P G) (rat : ∃ M, GeneralLinearGroup.map η M = T) :
    ∃ (β : Matrix Unit Ix ℚ) (w : ℂˣ),
      β.map η * (T.val-1) = 0 ∧ β.map η * C.val = w.val • row := by
  have hz : ((T.val-1) * C.val) * N = 0 := by rw [c.relation,mul_assoc,square,mul_zero]
  have ne : (T.val-1) * C.val ≠ 0 := fun h =>
    c.nontrivial (sub_eq_zero.mp (C.mul_left_inj.mp (h.trans (zero_mul _).symm)))
  obtain ⟨i,hi⟩ : ∃ i, ((T.val-1)*C.val) i 0 ≠ 0 := by
    by_contra! h
    apply ne
    ext i j
    fin_cases j
    · exact h i
    · exact (annihilator hz i).trans (by rw [h,zero_div];rfl)
  obtain ⟨M,eM⟩ := rat
  let f : Matrix Ix Ix ℚ →+* Sq := (algebraMap ℚ ℂ).mapMatrix
  have e : (M.val - 1).map η = T.val - 1 := by
    change f (M.val - 1) = _
    rw [map_sub,map_one,← eM]
    rfl
  let β : Matrix Unit Ix ℚ := Matrix.of fun _ j => (M.val - 1) i j
  have eq : β.map η = (T.val-1).submatrix (fun _ : Unit => i) id := by rw [← e];rfl
  refine ⟨β,Units.mk0 _ hi,?_,?_⟩
  · rw [eq]
    have nil := c.nil
    rw [sq] at nil
    exact Matrix.ext fun _ j => congrArg (fun A => A i j) nil
  · rw [eq]
    ext _ j
    change ((T.val-1)*C.val) i j = ((T.val-1)*C.val) i 0 * ![1,(1:ℂ)/3] j
    fin_cases j
    · simp
    · simpa [div_eq_mul_inv] using annihilator hz i

end JSP1045.Prym.Cusp
#print axioms JSP1045.Prym.Cusp.Comparison.row_exists
