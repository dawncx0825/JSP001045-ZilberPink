import OAI.AlgebraicGeometry.ZilberPink.Pink.GroupExponential
import OAI.NumberTheory.Transcendence.Groups.Root.Reflection
import OAI.NumberTheory.Transcendence.Shared.Grid.Matrix

/-! Exponentiating the two-dimensional Lie algebra [H,E]=E.
All matrix identities use the actual exponential in the ambient group. -/
noncomputable section
namespace JSP1045.PinkGrowth
open OAI.AlgebraicGeometry.ZilberPink.Pink
open OAI.NumberTheory.Transcendence Groups Matrix NormedSpace
open scoped Matrix.Norms.Operator
attribute [local instance 100] LieRing.ofAssociativeRing

variable {G : QGrp} {H E : G.lie}

lemma nil_of_unit (h : ⁅H,E⁆ = E) : IsNilpotent E.val := by
  have h' : H.val * E.val - E.val * H.val = E.val := congrArg Subtype.val h
  have eq (n : ℕ) : H.val * E.val^n - E.val^n * H.val = (n:ℂ) • E.val^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        _ = (H.val * E.val^n - E.val^n * H.val) * E.val +
              E.val^n * (H.val * E.val - E.val * H.val) := by
          rw [pow_succ,sub_mul,mul_sub,mul_assoc,mul_assoc,mul_assoc]
          abel
        _ = _ := by rw [ih,h',smul_mul_assoc,pow_succ,Nat.cast_succ,add_smul,one_smul]
  obtain ⟨n,hn⟩ := exists_nat_gt (2 * ‖H.val‖)
  refine ⟨n,?_⟩
  by_contra ne
  have z := (norm_sub_le (H.val * E.val^n) (E.val^n * H.val)).trans
    (add_le_add (norm_mul_le ..) (norm_mul_le ..))
  rw [eq,norm_smul,Complex.norm_natCast] at z
  nlinarith [mul_lt_mul_of_pos_right hn (norm_pos_iff.mpr ne)]

lemma nil_curve {X : G.lie} (h : IsNilpotent X.val) :
    (G.ex X).val = nilExp X.val := by
  apply Units.ext
  exact (Grid.exp_of_pow_zero ℚ (isNilpotent_iff_pow_card.mp h)).trans (nilExp_val_sum h).symm

lemma regular_orbit (h : ⁅H,E⁆ = E) :
    Regular (fun z : ℂ => G.mat (G.ex (z • E))) := by
  have hn (z : ℂ) : IsNilpotent (z • E.val) := (nil_of_unit h).smul z
  have f : Regular (fun z : ℂ => z • E.val) := by fun_prop
  refine (f.toNilExp hn).units_val.congr ?_
  intro z
  exact congrArg Units.val (nil_curve (G := G) (X := z • E) (hn z)).symm

lemma shift_ad (h : ⁅H,E⁆ = E) (z : ℂ) :
    G.ad (G.ex (z • E)) H = H - z • E := by
  apply Subtype.ext
  rw [G.ad_val]
  have e : ⁅z • E.val,H.val⁆ = -(z • E.val) := by
    have k : ⁅H.val,E.val⁆ = E.val := congrArg Subtype.val h
    rw [smul_lie,← lie_skew,k,smul_neg]
  have p := Root.action_exp ((nil_of_unit h).smul z) (x := H.val)
    (by rw [e,lie_neg,lie_self,neg_zero,lie_zero])
  rw [e,lie_neg,lie_self,neg_zero,smul_zero,add_zero] at p
  change (G.ex (z • E)).val.val * H.val * ((G.ex (z • E)).val⁻¹).val = H.val - z • E.val
  rw [nil_curve (X := z • E) ((nil_of_unit h).smul z),sub_eq_add_neg]
  exact p

lemma dilate_ad (h : ⁅H,E⁆ = E) (z : ℂ) :
    G.ad (G.ex (z • H)) E = Complex.exp z • E := by
  have k : H.val * E.val - E.val * H.val = E.val := congrArg Subtype.val h
  have c : SemiconjBy E.val (z • (1 : G.Mat) + z • H.val) (z • H.val) := by
    rw [SemiconjBy,mul_add,mul_smul_comm,mul_one,mul_smul_comm,smul_mul_assoc,← smul_add,
      add_comm,sub_eq_iff_eq_add'.mp k]
  have a : exp (z • (1 : G.Mat)) = Complex.exp z • (1 : G.Mat) := by
    rw [Complex.exp_eq_exp_ℂ,Algebra.smul_def,mul_one,Algebra.smul_def,mul_one,algebraMap_exp_comm]
    rfl
  have b := c.exp_right.eq
  erw [exp_add_of_commute (((Commute.one_left H.val).smul_left z).smul_right z),a,
    smul_mul_assoc,one_mul,mul_smul_comm] at b
  apply Subtype.ext
  rw [G.ad_val]
  change exp (z • H.val) * E.val * G.mat (G.ex (z • H))⁻¹ = Complex.exp z • E.val
  erw [← b,smul_mul_assoc,mul_assoc,
    show exp (z • H.val) = G.mat (G.ex (z • H)) from rfl,← G.mat_mul,mul_inv_cancel,G.mat_one,mul_one]

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.dilate_ad
#print axioms JSP1045.PinkGrowth.shift_ad
