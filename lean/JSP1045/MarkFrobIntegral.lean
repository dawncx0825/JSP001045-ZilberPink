import JSP1045.MarkFrobPlace
import OAI.NumberTheory.Transcendence.Modularity.Base
import OAI.NumberTheory.Transcendence.Shared.PadicSpread

/-! For any finitely generated ring of coefficients inside a
number field, choose an odd good prime and a lift of geometric Frobenius
fixing all the coefficients. -/
noncomputable section
set_option maxHeartbeats 24000
namespace JSP1045.FrobWeight
open OAI.NumberTheory.Transcendence Arith Arith.Local Filter IsLocalRing

variable (E : IntermediateField ℚ ℂ) [NumberField E]
    (D : Subalgebra ℤ E) [Algebra.FiniteType ℤ D]

theorem integral_coefficients :
    ∀ᶠ p : Nat.Primes in cofinite, ∃ r : D →+* integers (Qpbar p.val),
      (local_map (Modularity.ιp p)).comp r = E.val.toRingHom.comp D.val.toRingHom := by
  obtain ⟨s,hs⟩ := D.fg_iff_finiteType.mpr inferInstance
  have h : ∀ᶠ p : Nat.Primes in cofinite,
      ∀ a ∈ s, ‖(Modularity.ιp p).symm (a : ℂ)‖ ≤ 1 := by
    refine (eventually_all_finset s).mpr fun a _ => ?_
    filter_upwards [primes_eventually_norm_le_one.{0} (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a)]
      with p hp
    exact hp (Qpbar p.val) ((Modularity.ιp p).symm.toRingHom.comp E.val.toRingHom)
  filter_upwards [h] with p hp
  let f := (Modularity.ιp p).symm.toRingHom.comp E.val.toRingHom
  have hD : D ≤ (subalgebraOfSubring (integers (Qpbar p.val)).toSubring).comap f.toIntAlgHom := by
    rw [← hs]
    exact Algebra.adjoin_le fun x hx => hp x hx
  refine ⟨(f.comp D.val.toRingHom).codRestrict (integers (Qpbar p.val))
    (fun x => hD x.property),RingHom.ext fun x => ?_⟩
  exact (Modularity.ιp p).apply_symm_apply (x : E)

theorem choose_prime :
    ∃ (p : ℕ) (_ : Fact p.Prime) (n : ℕ) (σ : ℂ ≃ₐ[E] ℂ) (i : Qpbar p ≃+* ℂ)
      (τ : integers (Qpbar p) →+* integers (Qpbar p)) (r : D →+* integers (Qpbar p)),
      2 < p ∧ 0 < n ∧ (∀ x, local_map i (τ x) = σ (local_map i x)) ∧
      (∀ x, residue _ (τ x) ^ (p^n) = residue _ x) ∧
      (∀ a, τ (r a) = r a) ∧
      (local_map i).comp r = E.val.toRingHom.comp D.val.toRingHom := by
  obtain ⟨p,⟨r,hr⟩,hp⟩ := ((integral_coefficients E D).and
    (primes_tendsto.eventually (eventually_gt_atTop 2))).exists
  let i := Modularity.ιp p
  obtain ⟨n,σ,τ,hn,hσ,hτ⟩ := local_frobenius i E
  refine ⟨p.val,inferInstance,n,σ,i,τ,r,hp,hn,hσ,hτ,?_,hr⟩
  intro x
  apply (local_val i).inj
  have e : local_map i (r x) = algebraMap E ℂ x.val := DFunLike.congr_fun hr x
  rw [hσ,e,σ.commutes]

end JSP1045.FrobWeight
#print axioms JSP1045.FrobWeight.choose_prime
