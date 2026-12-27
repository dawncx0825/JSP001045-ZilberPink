import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Basic

/-! The space of functions on a finite set of nodes modulo constants.
A doubly transitive family of permutations suffices. -/
noncomputable section
namespace JSP1045.Prym

variable {K T G E : Type*} [Field K] [AddCommGroup E] [Module K E]

structure TwoTransitive (σ : G → Equiv.Perm T) (ρ : G → E ≃ₗ[K] E)
    (π : (T → K) →ₗ[K] E) : Prop where
  pair : ∀ i j a b, i ≠ j → a ≠ b → ∃ g, σ g i = a ∧ σ g j = b
  surj : Function.Surjective π
  kernel : ∀ v, π v = 0 ↔ ∀ i j, v i = v j
  perm : ∀ g v, π (v ∘ (σ g).symm) = ρ g (π v)

namespace TwoTransitive
variable {σ : G → Equiv.Perm T} {ρ : G → E ≃ₗ[K] E}
    {π : (T → K) →ₗ[K] E} (h : TwoTransitive σ ρ π)
include h

private theorem shift (g : G) (v : T → K) (f : ρ g (π v) = π v) (i j : T) :
    v i - v (σ g i) = v j - v (σ g j) := by
  have z : π (v ∘ (σ g).symm - v) = 0 := by rw [map_sub,h.perm,f,sub_self]
  simpa only [Pi.sub_apply,Function.comp_apply,Equiv.symm_apply_apply] using
    (h.kernel _).mp z (σ g i) (σ g j)

theorem fixed [CharZero K] (v : E) (fix : ∀ g, ρ g v = v) : v = 0 := by
  obtain ⟨x,rfl⟩ := h.surj v
  apply (h.kernel x).mpr
  intro i j
  by_cases e : i = j
  · rw [e]
  obtain ⟨g,a,b⟩ := h.pair i j j i e (Ne.symm e)
  have u := h.shift g x (fix g) i j
  rw [a,b,← neg_sub (x i)] at u
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show 2 * (x i - x j) = 0 by
    rw [two_mul,← eq_neg_iff_add_eq_zero]
    exact u)).resolve_left two_ne_zero)

theorem scalar [Finite T] (A : E →ₗ[K] E) (comm : ∀ g v, A (ρ g v) = ρ g (A v)) :
    ∃ c : K, ∀ v, A v = c • v := by
  classical
  cases subsingleton_or_nontrivial T with
  | inl s =>
    refine ⟨0, fun v => ?_⟩
    obtain ⟨x,rfl⟩ := h.surj v
    rw [(h.kernel _).mpr (fun i j => congrArg x (s.elim i j)),map_zero,smul_zero]
  | inr nt =>
    let := Fintype.ofFinite T
    let d : T → T → K := fun i j => if i = j then 1 else 0
    have move (g : G) (i : T) : ρ g (π (d i)) = π (d (σ g i)) := by
      rw [← h.perm]
      congr 1
      ext j
      simp [d,Equiv.eq_symm_apply]
    obtain ⟨i,j,ij⟩ := exists_pair_ne T
    obtain ⟨x,hx⟩ := h.surj (A (π (d i)))
    have off (k : T) (ik : i ≠ k) : x k = x j := by
      obtain ⟨g,a,b⟩ := h.pair i k i j ik ij
      have m : ρ g (π x) = π x := by rw [hx,← comm,move,a]
      have z := h.shift g x m k i
      rwa [a,b,sub_self,sub_eq_zero] at z
    let c := x i - x j
    have col : A (π (d i)) = c • π (d i) := by
      rw [← hx,← map_smul,← sub_eq_zero,← map_sub,h.kernel]
      have all (k : T) : (x - c • d i) k = x j := by
        by_cases e : i = k
        · subst k
          simp [d,c]
        · simp [d,e,off k e]
      exact fun a b => (all a).trans (all b).symm
    have columns (k : T) : A (π (d k)) = c • π (d k) := by
      obtain ⟨l,kl⟩ := exists_ne k
      obtain ⟨g,e,_⟩ := h.pair i j k l ij kl.symm
      rw [← e,← move,comm,col,map_smul]
    refine ⟨c,fun v => ?_⟩
    obtain ⟨y,rfl⟩ := h.surj v
    rw [show y = ∑ k, y k • d k from pi_eq_sum_univ y,map_sum,map_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smul,map_smul,columns,smul_comm]

end TwoTransitive
end JSP1045.Prym
#print axioms JSP1045.Prym.TwoTransitive.scalar
#print axioms JSP1045.Prym.TwoTransitive.fixed
