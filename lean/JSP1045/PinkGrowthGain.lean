import JSP1045.PinkGrowthShort

/-! A shortest vector in the transported lattice centralizes the short space.
This removes all real translations from the thickness estimate, with no
choice of a fundamental domain for the unipotent group. -/
noncomputable section
namespace JSP1045.PinkGrowth
open Submodule

variable {E : Type} [LieRing E] [LieAlgebra ℝ E] {L : Set E} {p : E → ℝ}

theorem shortest_commutes {C : ℝ} {q : E → ℝ} {v : E}
    (hl : ∀ x ∈ L, ∀ y ∈ L, ⁅x,y⁆ ∈ L)
    (hb : ∀ x y, q ⁅x,y⁆ ≤ C * q x * q y)
    (hv : v ∈ L) (pv : 0 < q v) (min : ∀ x ∈ L, x ≠ 0 → q v ≤ q x)
    {r : ℝ} (small : ∀ w ∈ L, p w ≤ r → C * q w < 1)
    (w : E) (hw : w ∈ low L p r) : ⁅w,v⁆ = 0 := by
  induction hw using Submodule.span_induction with
  | zero => exact zero_lie _
  | add x y _ _ ix iy => rw [add_lie,ix,iy,add_zero]
  | smul s x _ ix => rw [smul_lie,ix,smul_zero]
  | mem x hx =>
    by_contra ne
    have bad := (min _ (hl x hx.1 v hv) ne).trans (hb x v)
    exact (mul_lt_of_lt_one_left pv (small x hx.1 hx.2)).not_ge bad

/-- Compare two Hodge sizes on the same lattice. The size change on the
centralizer can be bounded independently of the unipotent translation. -/
theorem gain {C c u a D : ℝ} {q : E → ℝ} {e v : E}
    (hc : 0 ≤ C) (ha : 0 < a) (hd : 0 < D) (hu : 0 < u)
    (ratio : D * a ≤ c) (small : C * a * c * u < 1)
    (hl : ∀ x ∈ L, ∀ y ∈ L, ⁅x,y⁆ ∈ L)
    (hb : ∀ x y, q ⁅x,y⁆ ≤ C * q x * q y)
    (min : ∀ w ∈ L, w ≠ 0 → u ≤ p w)
    (hv : v ∈ L) (ne : v ≠ 0) (pv : 0 < q v)
    (m : ∀ x ∈ L, x ≠ 0 → q v ≤ q x)
    (dilate : ∀ w ∈ low L p (c * u), q w = a * p w)
    (he : e ∈ low L p (c * u))
    (distort : ∀ w : E, ⁅e,w⁆ = 0 → p w ≤ D * q w) : a * u ≤ q v := by
  have h (w : E) (hw : w ∈ L) (t : p w ≤ c * u) : C * q w < 1 := by
    rw [dilate _ (subset_span ⟨hw,t⟩),← mul_assoc]
    rw [mul_assoc (C * a)] at small
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left t (mul_nonneg hc ha.le)) small
  have commute := shortest_commutes hl hb hv pv m h e he
  by_contra! bad
  have close : p v ≤ c * u := calc
    _ ≤ D * q v := distort v commute
    _ ≤ D * (a * u) := mul_le_mul_of_nonneg_left bad.le hd.le
    _ ≤ c * u := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ratio hu.le
  rw [dilate _ (subset_span ⟨hv,close⟩)] at bad
  exact bad.not_ge (mul_le_mul_of_nonneg_left (min _ hv ne) ha.le)

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.gain
