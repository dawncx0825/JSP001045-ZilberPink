import OAI.AlgebraicGeometry.ZilberPink.Transport.BoundaryPair
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Div

/-! Strip off the order in the time coordinate, then find a direction
for which the residual polynomial does not vanish at the central face. -/
noncomputable section
namespace JSP1045.Prym
open OAI.AlgebraicGeometry.ZilberPink.Transport MvPolynomial
variable {R α : Type} [CommRing R]

theorem split_time [IsDomain R] [Infinite R] (d : MvPolynomial (Option α) R) (hd : d ≠ 0) :
    ∃ (p : MvPolynomial (Option α) R) (n : ℕ) (c : α → R),
      d = X none ^ n * p ∧ eval (splice c 0) p ≠ 0 := by
  let e := optionEquivLeft R α
  have h : e d ≠ 0 := (map_ne_zero_iff e e.injective).mpr hd
  obtain ⟨q,hq,nq⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd (e d) h 0
  rw [map_zero,sub_zero] at hq nq
  have nz : q.coeff 0 ≠ 0 := mt Polynomial.X_dvd_iff.mpr nq
  obtain ⟨c,hc⟩ := not_forall.mp (mt MvPolynomial.funext nz)
  rw [map_zero (eval c)] at hc
  refine ⟨e.symm q,(e d).rootMultiplicity 0,c,e.injective ?_,?_⟩
  · rw [map_mul,map_pow,e.apply_symm_apply,show e (X none) = Polynomial.X from
      optionEquivLeft_X_none _ _]
    exact hq
  · rw [show splice c 0 = (fun i => Option.elim i 0 c) by funext i;cases i <;> rfl,
      optionEquivLeft_elim_eval,show optionEquivLeft R α (e.symm q) = _ from
        e.apply_symm_apply q,← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_map]
    exact hc

lemma eval_change {T : Type} [CommRing T] (f : R →+* T) (z : Option α → R)
    (p : MvPolynomial (Option α) R) :
    f (eval z p) = eval₂Hom f (f ∘ z) p := by
  rw [map_eval]
  exact (eval₂_eq_eval_map f _ _).symm

end JSP1045.Prym
#print axioms JSP1045.Prym.split_time
