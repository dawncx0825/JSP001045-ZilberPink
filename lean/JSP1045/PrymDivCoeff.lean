import JSP1045.PrymDivShrink
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.AlgebraicClosure

/-! A finite list of algebraic coefficients suffices for a marked
divisor on the generic curve, including all the tests for extending
the sections to a dense open. -/
noncomputable section
set_option maxHeartbeats 100000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Limits Scheme Set
open OAI.NumberTheory.Transcendence SFT

variable {R : Type} [CommRing R] [IsDomain R] {f : R →+* ℂ}

lemma geometric_field (inj : Function.Injective f) :
    ∃ (k : Type) (_ : Field k) (i : R →+* k) (u : k →+* ℂ),
      IsAlgClosed k ∧ u.comp i = f ∧
      (letI := f.toAlgebra; ∀ a : k, IsAlgebraic R (u a)) := by
  let F := FractionRing R
  let g : F →+* ℂ := IsFractionRing.lift inj
  let := g.toAlgebra
  let K := algebraicClosure F ℂ
  let i := (algebraMap F K).comp (algebraMap R F)
  let e : K →+* ℂ := K.val.toRingHom
  refine ⟨K,inferInstance,i,e,IsAlgClosure.isAlgClosed F,?_,?_⟩
  · exact RingHom.ext (IsFractionRing.lift_algebraMap (K := F) inj)
  · let := f.toAlgebra
    have : IsScalarTower R F ℂ :=
      IsScalarTower.of_algebraMap_eq fun r => (IsFractionRing.lift_algebraMap (K := F) inj r).symm
    exact fun a => (IsFractionRing.isAlgebraic_iff R F ℂ).mpr
      (mem_algebraicClosure_iff.mp a.property)

variable {ι J : Type} [Finite ι] [Finite J]

namespace Embedding

theorem coefficients (X : SNC R) (z : J → (base (Sp R) ⟶ X.U))
    (D : Embedding X.bar ι) (hd : ∀ x, X.U.π.rdim x = 1)
    (inj : Function.Injective f) (N : ℕ) :
    ∃ F : Set ℂ, F.Finite ∧ (letI := f.toAlgebra; ∀ a ∈ F, IsAlgebraic R a) ∧
      ∀ (A : Type) (_ : CommRing A) (j : R →+* A) (v : A →+* ℂ),
      v.comp j = f → Function.Injective v → F ⊆ range v →
      ∃ (n : ℕ) (P Q : MvPolynomial ι A), N ≤ n ∧ 0 < n ∧
        P.IsHomogeneous n ∧ Q.IsHomogeneous (n*2) ∧
        (((D.pull (X.bar.cart (Sp.map j))).pull
          ((X.bar.baseChange (Sp.map j)).cart (Sp.map v))).success n
            (MvPolynomial.map v P) (MvPolynomial.map v Q)
            (((X.bar.baseChange (Sp.map j)).cart (Sp.map v)).hom ⁻¹'
              targets (X.baseChange (Sp.map j)) (liftMarks X z (Sp.map j)))) := by
  obtain ⟨k,_,i,u,_,e,alg⟩ := geometric_field inj
  let Y := X.baseChange (Sp.map i)
  have dim : ∀ x, Y.U.π.rdim x = 1 := fun x =>
    (Hom.rdim_baseChange (X.U.cart (Sp.map i)).pb x).trans (hd _)
  obtain ⟨n,P,Q,hn,hp,hP,hQ,H⟩ := generic Y (liftMarks X z (Sp.map i))
    (D.pull (X.bar.cart (Sp.map i))) dim N
  let U : Set ℂ := (MvPolynomial.map u P).coeffs
  let V : Set ℂ := (MvPolynomial.map u Q).coeffs
  have hU : U ⊆ range u := MvPolynomial.mem_range_map_iff_coeffs_subset.mp ⟨P,rfl⟩
  have hV : V ⊆ range u := MvPolynomial.mem_range_map_iff_coeffs_subset.mp ⟨Q,rfl⟩
  refine ⟨U ∪ V,(Finset.finite_toSet _).union (Finset.finite_toSet _),?_,?_⟩
  · intro a ha
    obtain ⟨b,rfl⟩ := union_subset hU hV ha
    exact alg b
  intro A _ j v hj hv sub
  obtain ⟨P',hP',ep⟩ := polynomial_lift hP hv (show U ⊆ range v from subset_union_left.trans sub)
  obtain ⟨Q',hQ',eq⟩ := polynomial_lift hQ hv (show V ⊆ range v from subset_union_right.trans sub)
  refine ⟨n,P',Q',hn,hp,hP',hQ',?_⟩
  rw [targets_baseChange]
  dsimp only [Y] at H
  rw [targets_baseChange] at H
  exact D.compare _ _ _ (e.trans hj.symm) ep eq H

end Embedding
end JSP1045.Prym
#print axioms JSP1045.Prym.Embedding.coefficients
