import JSP1045.PinkPolarLevel
import OAI.NumberTheory.Transcendence.Exponential.Siegel.Action

/-! Modular matrices induced by a fixed rational Darboux basis. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups Matrix QGrp Hodge PositiveForms
open Exponential.Siegel
open MixedTate.Jets (cx_inj)
attribute [local instance 100] LieRing.ofAssociativeRing

namespace DarbouxChart
variable {n : Type} [Fintype n] [DecidableEq n] {B : Matrix n n ℂ} (b : DarbouxChart B)
abbrev g (_b : DarbouxChart B) := Fintype.card n / 2

def linear (M : Matrix n n ℂ) := b.right * M * b.left

theorem linear_one : b.linear 1 = 1 := by rw [linear,Matrix.mul_one,b.right_left]

theorem left_gram : b.leftᵀ * (-B) * b.left = J (Fin b.g) ℂ := by
  rw [← b.form,left,← cx_transpose,← rx_transpose,← cx_mul,← cx_mul,← rx_mul,
    ← rx_mul,b.gram,rx_J,cx_J]

theorem linear_J {M} (e : Paired B M) :
    (b.linear M)ᵀ * J (Fin b.g) ℂ * b.linear M = J (Fin b.g) ℂ := by
  simp only [linear,transpose_mul,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc b.rightᵀ,← Matrix.mul_assoc _ b.right,b.right_form,
    Matrix.neg_mul,Matrix.mul_neg,← Matrix.mul_assoc _ M,← Matrix.mul_assoc Mᵀ,
    ← Matrix.mul_assoc Mᵀ,e,← Matrix.neg_mul,← Matrix.mul_assoc,b.left_gram]

theorem period_act {h k : Hodge (gl n)} (a : PositivePairing h B)
    (c : PositivePairing k B) {M : Matrix n n ℂ} {P : Gamma b.g}
    (hg : k.J * M = M * h.J) (e : P.mx ℂ = b.linear M) :
    b.period k = P⁻¹.act (b.period h) := by
  apply (b.siegel c).inj (P⁻¹.siegel (b.siegel a))
  apply cx_inj
  rw [Gamma.C_act _ (b.siegel a),Gamma.ad_apply,inv_inv,cx_mul,cx_mul,P.cx_mx,
    Gamma.cx_mx,b.weil c,b.weil a]
  have eq : b.right * k.J * b.left * P.mx ℂ =
      P.mx ℂ * (b.right * h.J * b.left) := by
    rw [e,linear]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc b.left b.right,b.left_right,Matrix.one_mul,
      ← Matrix.mul_assoc b.left b.right,b.left_right,Matrix.one_mul]
    rw [← Matrix.mul_assoc k.J,hg,Matrix.mul_assoc]
  rw [← eq,Matrix.mul_assoc _ (P.mx ℂ),P.mx_mul_inv,Matrix.mul_one]

theorem integral_linear {M} (e : Paired B M) {d : ℕ}
    (t : ∀ i j, DivisibleBy d (b.linear M i j - (1 : Matrix _ _ ℂ) i j)) :
    ∃ P : Gamma b.g, P.mx ℂ = b.linear M ∧
      ∃ A : Matrix (Idx b.g) (Idx b.g) ℤ, P.val = 1 + (d : ℤ) • A := by
  unfold DivisibleBy at t
  choose a ha using t
  let A := Matrix.of a
  let P := (1 : Matrix (Idx b.g) (Idx b.g) ℤ) + (d : ℤ) • A
  have eq : ix ℂ P = b.linear M := by
    rw [show P = 1 + (d : ℤ) • A from rfl,ix_add,ix_zsmul,ix_one,Int.cast_natCast]
    apply Matrix.ext
    intro i j
    rw [Matrix.add_apply,add_comm,← eq_sub_iff_add_eq]
    exact (ha i j).symm
  have mem : P ∈ symplecticGroup (Fin b.g) ℤ := by
    apply SymplecticGroup.mem_iff'.mpr
    apply ix_injective ℂ
    rw [ix_mul,ix_mul,ix_transpose,eq,ix_J,b.linear_J e]
  exact ⟨⟨P,mem⟩,eq,A,rfl⟩

theorem gal_left (σ) : twist σ b.left = b.left := by
  ext i j
  change σ ((b.left) i j) = _
  simp [left,cx,rx]

theorem gal_right (σ) : twist σ b.right = b.right := by
  ext i j
  change σ ((b.right) i j) = _
  simp [right,cx,rx]

end DarbouxChart

#print axioms DarbouxChart.integral_linear
#print axioms DarbouxChart.period_act
end JSP1045.PinkBridge
