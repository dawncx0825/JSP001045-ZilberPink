import JSP1045.PrymDivCouple
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Vertical

/-! Transformation of a vertical period differential equation by an
algebraic gauge with a single power of time as denominator. -/
noncomputable section
set_option maxHeartbeats 175000
namespace JSP1045.Prym.Lattice
open Matrix Filter Topology
open OAI.NumberTheory.Transcendence OAI.AlgebraicGeometry.ZilberPink
open Coefficients FlagGeneration.LogLattice
open scoped Matrix.Norms.Operator

variable {A n : Type} [CommRing A] [DecidableEq n] [Fintype n]
    {t : A} {σ : A →+* ℂ} {e : ℂ → A →+* ℂ}

def numerator (c : A) (U D E : Matrix n n A) (m : ℕ) :=
  D.adjugate * (U * D + c • (E - (m : A) • D))

lemma map_numerator (f : A →+* ℂ) (c : A) (U D E : Matrix n n A) (m : ℕ) :
    (numerator c U D E m).map f =
      numerator (f c) (U.map f) (D.map f) (E.map f) m := by
  have h : D.adjugate.map f = (D.map f).adjugate := f.map_adjugate D
  rw [numerator,numerator,Matrix.map_mul,h,Matrix.map_add,Matrix.map_mul,
    mat_map_smul,Matrix.map_sub,mat_map_smul,map_natCast]
  · exact map_sub f
  · exact map_add f

lemma dqinv (z : ℂ) (m : ℕ) :
    HasDerivAt (fun z => (q z ^ m)⁻¹) (-(m : ℂ) * tau * (q z ^ m)⁻¹) z := by
  induction m with
  | zero => simpa using (hasDerivAt_const z (1 : ℂ))
  | succ m ih =>
    have d := ih.mul ((dq z).inv (q_ne z))
    simp only [pow_succ,mul_inv] 
    convert d using 1
    simp only [Pi.inv_apply]
    push_cast
    have hz := q_ne z
    field_simp
    ring

lemma derivative {P D : ℂ → Matrix n n ℂ} {z c : ℂ} {U E : Matrix n n ℂ}
    (hp : HasDerivAt P (P z * (tau • (c⁻¹ • U))) z)
    (hd : HasDerivAt D (tau • E) z) (hc : c ≠ 0) (hu : (D z).det ≠ 0) (m : ℕ) :
    HasDerivAt (fun z => (q z ^ m)⁻¹ • (P z * D z))
      (((q z ^ m)⁻¹ • (P z * D z)) *
        (tau • ((c * (D z).det)⁻¹ • numerator c U (D z) E m))) z := by
  have red : D z * ((c * (D z).det)⁻¹ • numerator c U (D z) E m) =
      c⁻¹ • (U * D z) + (E - (m : ℂ) • D z) := by
    rw [numerator, Matrix.mul_smul, ← Matrix.mul_assoc,mul_adjugate,Matrix.smul_mul,
      Matrix.one_mul,smul_smul,show (c * (D z).det)⁻¹ * (D z).det = c⁻¹ by field_simp,
      smul_add,inv_smul_smul₀ hc]
  refine ((dqinv z m).smul (hp.mul hd)).congr_deriv ?_
  symm
  rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc,red]
  simp only [Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_assoc,smul_add,smul_sub,smul_smul]
  module

theorem gauge_eq {P : ℂ → Matrix n n ℂ} {D E U : Matrix n n A}
    {k l : ℕ} {a : A} (m : ℕ)
    (det : D.det = t ^ l * a)
    (ha : ∀ᶠ z in high, e z a ≠ 0) (time : ∀ᶠ z in high, e z t = q z)
    (hp : ∀ᶠ z in high, HasDerivAt P
        (P z * (tau • ((q z ^ k)⁻¹ • U.map (e z)))) z)
    (hd : ∀ᶠ z in high, HasDerivAt (fun z => D.map (e z)) (tau • E.map (e z)) z) :
    ∀ᶠ z in high, HasDerivAt (change e D m P)
      (change e D m P z * (tau • ((q z ^ (k+l) * e z a)⁻¹ •
        (numerator (t ^ k) U D E m).map (e z)))) z := by
  filter_upwards [hp,hd,ha,time] with z p d nz h
  have de : (D.map (e z)).det = q z ^ l * e z a := by
    rw [← RingHom.mapMatrix_apply,← RingHom.map_det,det,map_mul,map_pow,h]
  have he := derivative p d (pow_ne_zero _ (q_ne z))
    (de.symm ▸ mul_ne_zero (pow_ne_zero _ (q_ne z)) nz) m
  rw [map_numerator,map_pow,h,pow_add,_root_.mul_assoc,← de]
  exact he

end JSP1045.Prym.Lattice
#print axioms JSP1045.Prym.Lattice.derivative
