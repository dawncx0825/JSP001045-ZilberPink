import JSP1045.PrymNodeSections
import OAI.NumberTheory.Transcendence.Geo.Proj.General

/-! Simultaneous nonvanishing of finitely many complex linear
functionals on a homogeneous form can be achieved over the rationals. -/
noncomputable section
namespace JSP1045.Prym.NodeOrbit
open AlgebraicGeometry MvPolynomial Filter

variable {ι T : Type} [Finite T] {n : ℕ}

theorem rational_direction {P : MvPolynomial ι ℂ} (hp : P.IsHomogeneous n)
    (L : T → MvPolynomial ι ℂ →ₗ[ℂ] ℂ) (ok : ∀ t, L t P ≠ 0) :
    ∃ Q : MvPolynomial ι ℚ, Q.IsHomogeneous n ∧
      ∀ t, L t (MvPolynomial.map (algebraMap ℚ ℂ) Q) ≠ 0 := by
  classical
  let J := ↥P.support
  let s (t : T) (j : J) := L t (monomial j.val 1)
  have nz (t : T) : ∃ j, s t j ≠ 0 := by
    by_contra! h
    apply ok t
    rw [P.as_sum,map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [show monomial j (P.coeff j) = P.coeff j • monomial j (1 : ℂ) by
      rw [smul_monomial,smul_eq_mul,mul_one],map_smul,show L t (monomial j 1) = 0 from
        h ⟨j,hj⟩,smul_zero]
  have g : ∀ᶠ a in generalCoefficients J ℚ, ∀ t, 0 + ∑ j, a j • s t j ≠ 0 :=
    eventually_all.mpr fun t => eventually_sum_ne_zero ℚ (0 : ℂ) (nz t)
  obtain ⟨a,h⟩ := g.exists
  refine ⟨∑ j : J, monomial j.val (a j),IsHomogeneous.sum _ _ _ (fun j _ => ?_),fun t => ?_⟩
  · apply isHomogeneous_monomial
    rw [Finsupp.degree_eq_weight_one]
    exact hp (mem_support_iff.mp j.prop)
  · have ht := h t
    rw [zero_add] at ht
    rw [map_sum,map_sum]
    refine ne_of_eq_of_ne (Finset.sum_congr rfl fun j _ => ?_) ht
    rw [map_monomial,show monomial j.val (algebraMap ℚ ℂ (a j)) =
        (algebraMap ℚ ℂ (a j)) • monomial j.val (1 : ℂ) by
          rw [smul_monomial,smul_eq_mul,mul_one],map_smul,smul_eq_mul,Algebra.smul_def]

end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.rational_direction
