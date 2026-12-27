import JSP1045.PinkGrowthCount
import OAI.AlgebraicGeometry.ZilberPink.AG.GroupsDim
import OAI.NumberTheory.Transcendence.Groups.Affine.Dimension

/-! A dimension bound for images given by automorphic ratios.
It suffices to control the growth on finitely many local charts. -/
noncomputable section
namespace JSP1045.PinkGrowth
open Set Metric OAI.NumberTheory.Transcendence Groups
open OAI.AlgebraicGeometry.ZilberPink.AG

variable {κ : Type} [Finite κ] {d k : ℕ}

def evaluate (c : Box d k → ℂ) (u : Fin (d+1) → ℂ) : ℂ :=
  ∑ j, c j * ∏ i, u i ^ (j i).val

theorem nonzero_on_dense {s : Set (Fin (d+1) → ℂ)} (hs : zClosure s = univ)
    {c : Box d k → ℂ} (hc : ∃ j, c j ≠ 0) :
    ∃ u ∈ s, evaluate c u ≠ 0 := by
  let a (j : Box d k) : Fin (d+1) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (j i).val)
  have inj : Function.Injective a := fun j l h =>
    funext fun i => Fin.ext (DFunLike.congr_fun h i)
  let p := ∑ j, MvPolynomial.monomial (a j) (c j)
  have ev (u : Fin (d+1) → ℂ) : MvPolynomial.eval u p = evaluate c u := by
    unfold p evaluate
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rfl
  by_contra! H
  have zero : p = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    exact zInducing_id.mem_zClosure_iff_polynomial.mp (hs.ge (mem_univ x))
      p (fun u hu => (ev u).trans (H u hu))
  obtain ⟨j,hj⟩ := hc
  apply hj
  have e := congrArg (fun q : MvPolynomial (Fin (d+1)) ℂ => q.coeff (a j)) zero
  simpa [p,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial,inj.eq_iff] using e

/-- Each coordinate projection has a chartwise presentation in which
a nonzero evaluation on the given image forces a local doubling estimate. -/
def Growth (s : Set (κ → ℂ)) (d : ℕ) : Prop :=
  ∀ e : Fin (d+1) → κ, ∃ (A : Type) (_ : Fintype A) (b : ℕ)
    (f : ∀ k, Box d k → A → (Fin d → ℂ) → ℂ),
    (∀ k, 0 < k → ∀ j a, AnalyticOnNhd ℂ (f k j a) (closedBall 0 2)) ∧
    ∀ k, 0 < k → ∀ (c : Box d k → ℂ), (∃ x ∈ s, evaluate c (x ∘ e) ≠ 0) →
      Detected (f k) c ((2 : ℝ) ^ (b*k))

theorem Growth.dim_le {s : Set (κ → ℂ)} (h : Growth s d) : dimZ s ≤ d := by
  rw [dimZ_eq_zdim]
  rcases s.eq_empty_or_nonempty with rfl|hs
  · rw [zdim_empty]; exact Nat.zero_le _
  by_contra! hd
  obtain ⟨e,dense⟩ := (zInducing_id.exists_projection_iff (s := s) (n := d+1)).mpr ⟨hs,hd⟩
  obtain ⟨A,_,b,f,an,g⟩ := h e
  obtain ⟨k,hk,c,hc,hk'⟩ := box_dependence b f an
  obtain ⟨_,⟨x,hx,rfl⟩,ne⟩ := nonzero_on_dense dense hc
  exact hk' (g k hk c ⟨x,hx,ne⟩)

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.Growth.dim_le
