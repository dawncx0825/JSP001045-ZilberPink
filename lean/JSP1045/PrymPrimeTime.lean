import JSP1045.PrymRadialUnit
import OAI.NumberTheory.Transcendence.Groups.Affine.Locus
import Mathlib.Algebra.MvPolynomial.Division

/-! The time divisor on a polynomial chart or on any nonempty
principal restriction meeting it has a faithful complex generic point. -/
noncomputable section
namespace JSP1045.Prym.FreeBase
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Transport
open MvPolynomial Function Cardinal Algebra

variable {H : Hall} {α : Type} [Finite α]
    {B C : FreeBase (hallChart H) α}

def PrimeTime (B : FreeBase (hallChart H) α) : Prop :=
  (Ideal.span {B.t} : Ideal B.Y.A).IsPrime

theorem PolynomialBase.prime (h : B.PolynomialBase) : B.PrimeTime := by
  let e := RingEquiv.ofBijective B.coords ⟨B.coords_injective,h⟩
  have p : Prime (e (X none)) := (MulEquiv.prime_iff e).mpr X_prime
  rw [show e (X none) = B.t from eval₂Hom_X' ..] at p
  exact (Ideal.span_singleton_prime p.ne_zero).mpr p

theorem PrimeTime.inlet (h : B.PrimeTime) {l : Hom C.Y.H B.Y.H} {r : B.Y.A}
    (hl : l.Inlet r) (t : C.t = l.ψ B.t) : C.PrimeTime := by
  let := l.ψ.toAlgebra
  have := hl.away
  obtain ⟨j,_,z,_⟩ := C.reach 1 one_ne_zero
  have dis : Disjoint ((Submonoid.powers r : Submonoid B.Y.A) : Set B.Y.A)
      (Ideal.span {B.t} : Ideal B.Y.A) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n,rfl⟩ hm
    obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp hm
    change r ^ n = B.t * a at ha
    have w := (hl.unit.pow n).map j.ψ
    rw [← map_pow,ha,map_mul,← t,map_mul,z,zero_mul] at w
    exact w.ne_zero rfl
  have pr := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers r) C.Y.A _ h dis
  rw [Ideal.map_span, Set.image_singleton] at pr
  unfold PrimeTime
  rw [t]
  exact pr

theorem PrimeTime.point (h : B.PrimeTime) :
    ∃ σ : B.Y.A →ₐ[H.E] ℂ, ∀ x, σ x = 0 ↔ B.t ∣ x := by
  let I : Ideal B.Y.A := Ideal.span {B.t}
  have : I.IsPrime := h
  have c : ℵ₀ ≤ Algebra.trdeg H.E ℂ := by
    have : Countable H.E := (Module.finBasis ℚ H.E).equivFun.injective.countable
    have : Uncountable ℂ := Complex.ofReal_injective.uncountable
    obtain ⟨_,k⟩ := exists_isTranscendenceBasis H.E ℂ
    rw [← k.cardinalMk_eq_trdeg,
      ← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ k
        (by exact mk_le_aleph0) aleph0_lt_mk]
    exact aleph0_lt_mk.le
  obtain ⟨f,hf⟩ := Groups.exists_injective_algHom (A := B.Y.A ⧸ I)
    (trdeg_lt_aleph0_of_finiteType.le.trans c)
  refine ⟨f.comp (Ideal.Quotient.mkₐ H.E I),fun x => ?_⟩
  rw [AlgHom.comp_apply,← map_zero f,hf.eq_iff,Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton

end JSP1045.Prym.FreeBase
#print axioms JSP1045.Prym.FreeBase.PrimeTime.point
