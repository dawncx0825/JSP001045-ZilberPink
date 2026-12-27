import JSP1045.PrymAxisCircle
import JSP1045.PrymAxisFixed

/-! Moderate growth for the full quotient period in any algebraically
split de Rham frame, with arbitrary center map. -/
noncomputable section
set_option maxHeartbeats 370000
namespace JSP1045.Prym.Disk
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Transport
open Lattice.Chart
variable {S J : Hall} {b : CurveInduction S} {o : Hom J b.Y.H}
    {n m : Type} [DecidableEq n] [Fintype n] [Fintype m] [DecidableEq m] {V : Coeff (H b) n}
    {M : J.Mark → Matrix m n ℂ}

lemma moderate_split (P : J.Mark → GL m ℂ) (d : Matrix m n J.A) (u : Matrix n m J.A)
    (right : d * u = 1) (E : J.Mark → GL n ℂ) (Q : Matrix m n ℂ)
    (p : ∀ s, (P s).val * d.map (J.eval s) = Q * (E s).val) (e : Moderate E) :
    Moderate P := by
  have id (s) : (P s).val = Q * (E s).val * u.map (J.eval s) := by
    rw [← p,Matrix.mul_assoc,← Matrix.map_mul,right,Matrix.map_one,Matrix.mul_one] <;> simp
  let D := (E J.zero).val * u.map (J.eval J.zero) * (P J.zero)⁻¹.val
  have inv : Q * D = 1 := by
    unfold D
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← id,Units.mul_inv]
  intro X _ _ _ x c a g h
  obtain ⟨pos,neg⟩ := e x c a g h
  constructor
  · exact (((Growth.mat_const Q).mul pos).mul (h.mat u)).congr fun i => (id _).symm
  · refine (((h.mat d).mul neg).mul (Growth.mat_const D)).congr fun i => ?_
    change d.map (J.eval (x i)) * (E (x i))⁻¹.val * D = (P (x i))⁻¹.val
    have l : d.map (J.eval (x i)) = (P (x i))⁻¹.val * (Q * (E (x i)).val) := by
      rw [← p,← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul]
    rw [l,Matrix.mul_assoc _ (Q * _),Matrix.mul_assoc Q,Units.mul_inv,Matrix.mul_one,
      Matrix.mul_assoc,inv,Matrix.mul_one]

theorem moderate_quotient (z : o.ψ b.t = 0) (good : V.Good)
    (c : Continuous M) (R : ∀ s, Bank.ImageAt b (o.pt (J.loc s)) V (M s))
    (P : J.Mark → GL m ℂ) (d : Matrix m n J.A) (u : Matrix n m J.A)
    (right : d * u = 1) (per : ∀ s, (P s).val * d.map (J.eval s) = M s) :
    Moderate P := by
  let := Fintype.ofFinite b.ι
  obtain ⟨k,⟨A⟩⟩ := axes_radius (b := b) z
  obtain ⟨E,Q,q⟩ := A.fixed good c R
  intro X _ _ _ x cx sa g gr
  refine moderate_split P d u right (fun s => E.F s 0) (Q.map (algebraMap ℚ ℂ))
    (fun s => (per s).trans (q s).symm) ?_ x cx sa g gr
  intro Y _ _ _ y cy ay gy hy
  exact E.moderate good y cy ay gy hy

end JSP1045.Prym.Disk
#print axioms JSP1045.Prym.Disk.moderate_quotient
