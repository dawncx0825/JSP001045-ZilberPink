import Mathlib.Algebra.Lie.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Short-vector spans in an integral Lie algebra. We work with an arbitrary
nonnegative size, so changing a Hodge metric needs no new typeclass instance.
The short-vector inner-ideal argument is inspired by Sernau,
Hermitian/Cusp/Descent. Here the thresholds are obtained by iterating an
explicit quadratic polynomial. -/
noncomputable section
namespace JSP1045.PinkGrowth

open Module Submodule

def low {E : Type} [AddCommGroup E] [Module ℝ E] (L : Set E) (p : E → ℝ) (r : ℝ) :=
  Submodule.span ℝ {v | v ∈ L ∧ p v ≤ r}

def threshold (C : ℝ) : ℕ → ℝ
  | 0 => C
  | n+1 => C^3 * threshold C n ^ 2

theorem threshold_mono {C : ℝ} (hc : 1 ≤ C) : Monotone (threshold C) := by
  apply monotone_nat_of_le_succ
  intro n
  have h (v : ℝ) (hv : 1 ≤ v) : v ≤ C^3 * v^2 :=
    (show v ≤ v^2 by nlinarith).trans (le_mul_of_one_le_left (sq_nonneg v) (one_le_pow₀ hc))
  rw [threshold]
  apply h
  induction n with
  | zero => exact hc
  | succ n ih => rw [threshold]; exact ih.trans (h _ ih)

section
variable {E : Type} [AddCommGroup E] [Module ℝ E] {L : Set E} {p : E → ℝ}

lemma low_mono : Monotone (low L p) :=
  fun _ _ h => span_mono fun _ hx => ⟨hx.1,hx.2.trans h⟩

lemma low_zero {r u : ℝ} (h : r < u) (min : ∀ v ∈ L, v ≠ 0 → u ≤ p v) :
    low L p r = ⊥ :=
  span_eq_bot.mpr fun v hv => by
    by_contra he
    exact h.not_ge ((min v hv.1 he).trans hv.2)

variable [FiniteDimensional ℝ E]

theorem gap (L : Set E) (p : E → ℝ) {C u : ℝ} (hc : 1 ≤ C) (hu : 0 < u) :
    ∃ c : ℝ, C ≤ c ∧ c ≤ threshold C (finrank ℝ E) ∧
      low L p (c * u) = low L p (C^3 * c^2 * u) := by
  let V := fun n => low L p (threshold C n * u)
  have hm : Monotone V := fun _ _ e =>
    low_mono (mul_le_mul_of_nonneg_right (threshold_mono hc e) hu.le)
  suffices ∃ n ≤ finrank ℝ E, V n = V (n+1) by
    obtain ⟨n,hn,e⟩ := this
    exact ⟨threshold C n,threshold_mono hc (Nat.zero_le n),threshold_mono hc hn,e⟩
  by_contra! h
  have lb (n : ℕ) (hn : n ≤ finrank ℝ E + 1) : n ≤ finrank ℝ (V n) := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega))
        (Submodule.finrank_lt_finrank_of_lt ((hm (Nat.le_succ n)).lt_of_ne (h n (by omega)))))
  exact (Nat.not_succ_le_self _) ((lb _ le_rfl).trans (Submodule.finrank_le _))

end

variable {E : Type} [LieRing E] [LieAlgebra ℝ E] {L : Set E} {p : E → ℝ}

lemma low_bracket {C a b : ℝ} (hc : 1 ≤ C) (hp : ∀ x, 0 ≤ p x)
    (hl : ∀ x ∈ L, ∀ y ∈ L, ⁅x,y⁆ ∈ L)
    (hb : ∀ x y, p ⁅x,y⁆ ≤ C * p x * p y)
    {x y : E} (hx : x ∈ low L p a) (hy : y ∈ low L p b) :
    ⁅x,y⁆ ∈ low L p (C * a * b) := by
  let W := low L p (C * a * b)
  induction hx using Submodule.span_induction with
  | zero => rw [zero_lie]; exact W.zero_mem
  | add x y _ _ ix iy => rw [add_lie]; exact W.add_mem ix iy
  | smul s x _ ix => rw [smul_lie]; exact W.smul_mem s ix
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | zero => rw [lie_zero]; exact W.zero_mem
    | add y z _ _ iy iz => rw [lie_add]; exact W.add_mem iy iz
    | smul s y _ iy => rw [lie_smul]; exact W.smul_mem s iy
    | mem y hy =>
      have co := zero_le_one.trans hc
      exact subset_span ⟨hl x hx.1 y hy.1,(hb x y).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hx.2 co) hy.2 (hp y)
          (mul_nonneg co ((hp x).trans hx.2)))⟩

def InnerAbelian (V : Submodule ℝ E) : Prop :=
  (∀ v ∈ V, ∀ w ∈ V, ⁅v,w⁆ = 0) ∧ (∀ v ∈ V, ∀ w ∈ V, ∀ x : E, ⁅v,⁅w,x⁆⁆ ∈ V)

variable [FiniteDimensional ℝ E]

theorem short_space {C u : ℝ} (hc : 1 ≤ C) (hu : 0 < u)
    (hp : ∀ x, 0 ≤ p x) (hl : ∀ x ∈ L, ∀ y ∈ L, ⁅x,y⁆ ∈ L)
    (hb : ∀ x y, p ⁅x,y⁆ ≤ C * p x * p y)
    (min : ∀ v ∈ L, v ≠ 0 → u ≤ p v)
    (sp : low L p (C / u) = ⊤)
    (small : C * threshold C (finrank ℝ E)^2 * u < 1) :
    ∃ c : ℝ, C ≤ c ∧ c ≤ threshold C (finrank ℝ E) ∧ InnerAbelian (low L p (c * u)) := by
  obtain ⟨c,hc₁,hc₂,e⟩ := gap L p hc hu
  refine ⟨c,hc₁,hc₂,?_,?_⟩
  · intro v hv w hw
    have h : C * (c*u) * (c*u) < u := by
      have h' : C * c^2 * u < 1 :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hc₂ 2)
            (by linarith)) hu.le) small
      nlinarith [mul_lt_mul_of_pos_right h' hu]
    have b := low_bracket hc hp hl hb hv hw
    rw [low_zero h min] at b
    exact b
  · intro v hv w hw x
    have hx : x ∈ low L p (C/u) := sp.symm ▸ Submodule.mem_top
    have b := low_bracket hc hp hl hb hv (low_bracket hc hp hl hb hw hx)
    rw [show C * (c*u) * (C * (c*u) * (C/u)) = C^3 * c^2 * u by field_simp,← e] at b
    exact b

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.short_space
