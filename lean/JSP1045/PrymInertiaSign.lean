import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CyclotomicConjugation

/-! A square-zero variation. Inverse inertia on a smooth curve is
written as 1+N. The cyclotomic factor of N cancels that of cup product.
For a transported vanishing class it suffices to know a single
nonzero value of the monodromy pairing. -/
noncomputable section
namespace JSP1045.Prym.Inertia
open Matrix Filter Topology
open OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CyclotomicConjugation
open scoped Matrix.Norms.Elementwise
local notation "K" => ℚ_[2]

variable {n : Type} [DecidableEq n] [Fintype n] {N T : Matrix n n K} {c : K}

lemma power (nil : N * N = 0) (j : ℕ) :
    (1 + N) ^ j = 1 + (j : K) • N := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,ih,Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,
      Matrix.smul_mul,nil,smul_zero,add_zero,Nat.cast_succ,add_smul,one_smul]
    abel

lemma scaled (nil : N * N = 0) (sc : Scale c T (1 + N) (1 + N)) :
    T * N = c • (N * T) := by
  obtain ⟨k,hk,he⟩ := sc
  have l : Tendsto (fun i => (1 + N)^(k i) * T) atTop (𝓝 (T + c • (N * T))) := by
    refine (tendsto_const_nhds.add (hk.smul_const (N * T))).congr fun i => ?_
    rw [power nil,Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul]
  have e := tendsto_nhds_unique he l
  rw [Matrix.mul_add,Matrix.mul_one] at e
  exact add_left_cancel e

lemma sign (nil : N * N = 0) (sc : Scale c T (1 + N) (1 + N))
    (B : (n → K) →ₗ[K] (n → K) →ₗ[K] K)
    (x : n → K) (nz : B x (N *ᵥ x) ≠ 0)
    (sym : ∀ y, B y (N *ᵥ x) = B x (N *ᵥ y))
    (cup : c * B (T *ᵥ x) (T *ᵥ (N *ᵥ x)) = B x (N *ᵥ x))
    {a : K} (eig : T *ᵥ (N *ᵥ x) = a • (N *ᵥ x)) : a = 1 ∨ a = -1 := by
  have e : c • (N *ᵥ (T *ᵥ x)) = a • (N *ᵥ x) := by
    rw [← eig,mulVec_mulVec,mulVec_mulVec,scaled nil sc,smul_mulVec]
  rw [eig,map_smul,smul_eq_mul,sym,mul_left_comm,← smul_eq_mul c,← map_smul,e,
    map_smul,smul_eq_mul,← mul_assoc] at cup
  exact mul_self_eq_one_iff.mp (mul_right_cancel₀ nz (cup.trans (one_mul _).symm))

end JSP1045.Prym.Inertia
#print axioms JSP1045.Prym.Inertia.sign
