import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodOperations
import OAI.NumberTheory.Transcendence.Arith.Local.StdEmb
import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Specialization
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! A geometric Frobenius at an odd prime has the expected Tate
character. The reduction map separates all dyadic roots of unity. -/
noncomputable section
namespace JSP1045.FrobWeight
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Arith.Local
  PeriodRelations.FinitePlaces.EtaleRealization

variable {R L : Type} [CommRing R] [Field L]
    {w : R →+* L} {j : R →+* ℂ} {p q : ℕ}

lemma dyadic_faithful [IsDomain R] (h2 : (2 : L) ≠ 0) (n : ℕ) {x y : R}
    (hx : x ^ 2^n = 1) (hy : y ^ 2^n = 1) (he : w x = w y) : x = y := by
  induction n generalizing x y with
  | zero => simpa using (hx.trans hy.symm)
  | succ n ih =>
    have h : x^2 = y^2 := ih
      (by rw [← pow_mul,← pow_succ']; exact hx)
      (by rw [← pow_mul,← pow_succ']; exact hy)
      (by rw [map_pow,map_pow,he])
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
    · exact h
    have ne : w y ≠ 0 := ((IsUnit.of_pow_eq_one hy (by positivity)).map w).ne_zero
    rw [h,map_neg] at he
    exact False.elim (mul_ne_zero h2 ne (by rw [two_mul,← neg_eq_iff_add_eq_zero]; exact he))

lemma dyadic_lift (hj : IsVal p j) (n : ℕ) {x : ℂ}
    (hx : x ^ 2^n = 1) : ∃ y : R, j y = x := by
  rcases hj.val x with hx'|⟨a,ha⟩
  · exact hx'
  have h : (x⁻¹)^(2^n-1) * x⁻¹ = 1 := by
    rw [← pow_succ,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity) : 1 ≤ 2^n),inv_pow,hx,inv_one]
  exact ⟨a^(2^n-1),by rw [map_pow,ha]; exact (inv_eq_of_mul_eq_one_left h).symm.trans (inv_inv x)⟩

lemma dyadic_character (σ : ℂ ≃+* ℂ) (q : ℕ)
    (h : ∀ (n : ℕ) (z : ℂ), z ^ 2^n = 1 → (σ z)^q = z) :
    (cyclotomicCharacter ℂ 2 σ).val * q = 1 := by
  refine PadicInt.ext_of_toZModPow.mp fun n => ?_
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ (2^n)
  let a := PadicInt.toZModPow n (cyclotomicCharacter ℂ 2 σ).val
  have e : z ^ (a.val*q) = z ^ (1:ℕ) := by
    rw [pow_mul,pow_one,show z^a.val = σ z from
      (cyclotomicCharacter.spec _ _ _ hz.pow_eq_one).symm,h n z hz.pow_eq_one]
  have eq : a.val*q ≡ 1 [MOD 2^n] := by
    apply hz.pow_inj (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity))
    have hmod (m : ℕ) : z ^ (m % 2^n) = z^m := by rw [hz.eq_orderOf,pow_mod_orderOf]
    rw [hmod,hmod,e]
  have e' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr eq
  rw [Nat.cast_mul,ZMod.natCast_zmod_val,Nat.cast_one] at e'
  rw [map_mul,map_natCast,map_one]
  exact e'

lemma frobenius_character (hj : IsVal p j) (h2 : (2 : L) ≠ 0)
    (σ : ℂ ≃+* ℂ) (τ : R →+* R)
    (e : ∀ x, j (τ x) = σ (j x)) (h : ∀ x, w (τ x)^q = w x) :
    (cyclotomicCharacter ℂ 2 σ).val * q = 1 := by
  have := hj.domain
  apply dyadic_character
  intro n z hz
  obtain ⟨a,rfl⟩ := dyadic_lift hj n hz
  have ha : a ^ 2^n = 1 := hj.inj (by rw [map_pow,hz,map_one])
  have hb : (τ a ^ q) ^ 2^n = 1 := by rw [← pow_mul,mul_comm,pow_mul,← map_pow,ha,map_one,one_pow]
  have E := dyadic_faithful (w := w) h2 n hb ha (by rw [map_pow,h])
  rw [← e,← map_pow,E]

lemma frobenius_chi {H : Hall} {x : H.Pt}
    (hj : IsVal p j) (h2 : (2 : L) ≠ 0)
    (σ : ℂ ≃+* ℂ) (τ : R →+* R) (hs : ∀ a, σ (x a) = x a)
    (e : ∀ y, j (τ y) = σ (j y)) (h : ∀ y, w (τ y)^q = w y) :
    ‖stdEmbInt 2 (H.chi 2 (H.via σ.toRingHom hs)).val‖^2 = (q:ℝ)^(-2:ℤ) := by
  let := PeriodSystems.TateCharacter.Theory.holds
  rw [H.chi_via 2 σ hs]
  have E := congrArg (stdEmbInt 2) (frobenius_character hj h2 σ τ e h)
  rw [map_mul,map_natCast,map_one] at E
  rw [← inv_eq_of_mul_eq_one_left E,norm_inv,Complex.norm_natCast]
  norm_num

end JSP1045.FrobWeight
#print axioms JSP1045.FrobWeight.frobenius_chi
