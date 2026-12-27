import JSP1045.PrymDivTransport

/-! Shrinking around a generic specialization preserving the whole
marked boundary and the chosen polynomials. -/
noncomputable section
set_option maxHeartbeats 94000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Limits Scheme Set PrimeSpectrum
open OAI.NumberTheory.Transcendence SFT

variable {R A k : Type} [CommRing R] [CommRing A] [Field k] {φ : R →+* k}

lemma dense_field (hφ : Function.Injective φ) : DenseRange (Sp.map φ) :=
  (denseRange_comap_iff_ker_le_nilRadical φ).mpr
    ((RingHom.injective_iff_ker_eq_bot φ).mp hφ ▸ bot_le)

lemma choose_basic {U : (Sp R).Opens} (hu : range (Sp.map φ) ⊆ U) :
    ∃ b : R, φ b ≠ 0 ∧ ∀ (A : Type) (_ : CommRing A) (u : R →+* A),
      IsUnit (u b) → range (Sp.map u) ⊆ U := by
  let x : PrimeSpectrum k := ⟨⊥,inferInstance⟩
  have h : PrimeSpectrum.comap φ x ∈ U := hu ⟨x,rfl⟩
  obtain ⟨_,⟨b,rfl⟩,hb,sub⟩ := isTopologicalBasis_basic_opens.mem_nhds_iff.mp
    (U.isOpen.mem_nhds h)
  refine ⟨b,hb,?_⟩
  rintro B _ u ub _ ⟨y,rfl⟩
  apply sub
  change u b ∉ y.asIdeal
  exact fun m => y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ m ub)

namespace Embedding

variable {ι J : Type} [Finite ι] (X : SNC R) (z : J → (base (Sp R) ⟶ X.U))
    (D : Embedding X.bar ι) {n : ℕ} {P Q : MvPolynomial ι R}

theorem shrink (hφ : Function.Injective φ) (hn : 0 < n)
    (hp : P.IsHomogeneous n) (hq : Q.IsHomogeneous (n*2))
    (H : (D.pull (X.bar.cart (Sp.map φ))).success n (MvPolynomial.map φ P)
      (MvPolynomial.map φ Q) ((X.bar.cart (Sp.map φ)).hom ⁻¹' targets X z)) :
    ∃ b : R, φ b ≠ 0 ∧ ∀ (A : Type) (_ : CommRing A) (u : R →+* A),
      IsUnit (u b) → (D.pull (X.bar.cart (Sp.map u))).success n
        (MvPolynomial.map u P) (MvPolynomial.map u Q)
        (targets (X.baseChange (Sp.map u)) (liftMarks X z (Sp.map u))) := by
  have hL := D.ample.pow hn
  have hs := D.reg hp
  have hh := D.reg hq
  rw [pow_mul] at hh
  rw [success,D.pull_eval,D.pull_eval] at H
  have ht := H.1
  change Transverse _ (((X.bar.cart (Sp.map φ)).hom.lineMap D.L)^n) _ _ at ht
  rw [← map_pow] at ht
  obtain ⟨U,hU,good⟩ := Transverse.spread_open hs hh (X.bar.cart (Sp.map φ)).pb ht
  have inc := targets_extend X z (dense_field hφ) hs H.2
  obtain ⟨b,hb,sub⟩ := choose_basic hU
  refine ⟨b,hb,fun A _ u hu => ?_⟩
  rw [success,D.pull_eval,D.pull_eval,targets_baseChange]
  have ht' := Transverse.pull_good hL hs hh (X.bar.cart (Sp.map u)).pb
    ((preimage_mono (sub A _ u hu)).trans good)
  rw [map_pow] at ht'
  exact ⟨ht',fun x hx => mt (Hom.isUnit_rawMap _ _ x).mp (inc _ hx)⟩

end Embedding
end JSP1045.Prym
#print axioms JSP1045.Prym.Embedding.shrink
