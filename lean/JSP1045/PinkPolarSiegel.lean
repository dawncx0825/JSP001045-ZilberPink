import JSP1045.PinkPolarBracket
import OAI.NumberTheory.Transcendence.Exponential.Siegel.Darboux
import OAI.NumberTheory.Transcendence.Exponential.Siegel.Rational
import OAI.NumberTheory.Transcendence.Exponential.CM.PosDef
import OAI.NumberTheory.Transcendence.Groups.RationalPoint

/-! A rational symplectic chart fixed over the whole domain. The convention
for the Siegel alternating form is the negative of the Pink shear form. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink
open OAI.NumberTheory.Transcendence Groups Matrix QGrp PositiveForms
open Exponential.Siegel
open MixedTate.Jets (cx_re cx_inj symH symH_val hMatrix)
open scoped ComplexOrder
variable {n : Type} [Fintype n] [DecidableEq n] {B : Matrix n n ℂ}

structure DarbouxChart (B : Matrix n n ℂ) where
  F : Matrix n n ℚ
  form : cx (rx F) = -B
  P : Matrix n (Idx (Fintype.card n / 2)) ℚ
  Q : Matrix (Idx (Fintype.card n / 2)) n ℚ
  pq : P * Q = 1
  qp : Q * P = 1
  gram : Pᵀ * F * P = J _ ℚ

private theorem real_positive {h : Hodge (gl n)} (a : PositivePairing h B)
    {F : Matrix n n ℚ} (ef : cx (rx F) = -B) :
    (rx F * h.J.map Complex.re).PosDef := by
  apply (Exponential.posDef_map_ofReal_iff _).mp
  change (cx _).PosDef
  rw [cx_mul,ef,cx_re a.violin.2.1.real,neg_mul]
  exact a.pos

theorem darboux_chart {h : Hodge (gl n)} (a : PositivePairing h B) :
    Nonempty (DarbouxChart B) := by
  obtain ⟨M,e⟩ := isRationalPoint_matrix_iff_range.mp a.bow.rat
  have em : cx (rx M) = B := by
    rw [← e]; ext i j; simp [cx,rx]
  have ef : cx (rx (-M)) = -B := by rw [rx_neg,cx_neg,em]
  have skew : (-M)ᵀ = -(-M) := by
    apply rx_injective
    apply cx_inj
    rw [rx_transpose,cx_transpose,rx_neg (-M),cx_neg,ef,transpose_neg,a.bow.skew]
  have unit := (rx_unit (-M)).mp (isUnit_of_mul_isUnit_left (real_positive a ef).isUnit)
  obtain ⟨g,P,Q,pq,qp,gram⟩ := darboux_matrix (-M) skew unit
  have rank : g = Fintype.card n / 2 := by
    have t := trace_mul_comm P Q
    rw [pq,qp,trace_one,trace_one,Nat.cast_inj] at t
    simp only [Fintype.card_sum,Fintype.card_fin] at t
    omega
  subst g
  exact ⟨⟨-M,ef,P,Q,pq,qp,gram⟩⟩

namespace DarbouxChart
variable (b : DarbouxChart B)

abbrev left := cx (rx b.P)
abbrev right := cx (rx b.Q)

theorem left_right : b.left * b.right = 1 := by
  rw [left,right,← cx_mul,← rx_mul,b.pq,rx_one,cx_one]

theorem right_left : b.right * b.left = 1 := by
  rw [left,right,← cx_mul,← rx_mul,b.qp,rx_one,cx_one]

theorem right_form : b.rightᵀ * J _ ℂ * b.right = -B := by
  have gram : b.leftᵀ * (-B) * b.left = J (Fin (Fintype.card n / 2)) ℂ := by
    rw [← b.form,left,← cx_transpose,← rx_transpose,← cx_mul,← cx_mul,← rx_mul,
      ← rx_mul,b.gram,rx_J,cx_J]
  rw [← gram,← Matrix.mul_assoc,← Matrix.mul_assoc,← transpose_mul,b.left_right,transpose_one,Matrix.one_mul,
    Matrix.mul_assoc,b.left_right,Matrix.mul_one]

def period (h : Hodge (gl n)) := ofC (rx b.Q * h.J.map Complex.re * rx b.P)

theorem valid {h : Hodge (gl n)} (a : PositivePairing h B) :
    Valid (rx b.Q * h.J.map Complex.re * rx b.P) := by
  have sq : h.J.map Complex.re * h.J.map Complex.re = -1 := by
    apply cx_inj
    rw [cx_mul,cx_re a.violin.2.1.real,cx_neg,cx_one]
    simpa [sign] using a.violin.2.1.sq
  exact valid_of_darboux _ _ sq (real_positive a b.form) _ _
    (by rw [← rx_mul,b.pq,rx_one]) (by rw [← rx_mul,b.qp,rx_one])
    (by rw [← rx_transpose,← rx_mul,← rx_mul,b.gram,rx_J])

theorem siegel {h : Hodge (gl n)} (a : PositivePairing h B) :
    IsSiegel (b.period h) := (b.valid a).ofC_siegel

theorem weil {h : Hodge (gl n)} (a : PositivePairing h B) :
    cx (C (b.period h)) = b.right * h.J * b.left := by
  rw [period,(b.valid a).C_ofC,cx_mul,cx_mul,cx_re a.violin.2.1.real]

theorem hodge {h : Hodge (gl n)} (a : PositivePairing h B) (s : SDel) :
    (symH (b.period h) s).val * b.right = b.right * (h.rep s).val := by
  rw [symH_val (b.siegel a),b.weil a,a.violin.2.2]
  simp only [hMatrix,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,
    Matrix.mul_assoc,b.left_right]
end DarbouxChart

variable {m : PointedDomain} {p : Middle m}

theorem polar_charts (A : PolarFamily p) :
    Nonempty (∀ i, DarbouxChart (A.form i)) :=
  ⟨fun i => (darboux_chart (A.pos i m.pt)).some⟩

#print axioms polar_charts
#print axioms DarbouxChart.hodge
#print axioms DarbouxChart.right_form
end JSP1045.PinkBridge
