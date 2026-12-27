import JSP1045.PinkGrowthSteps

/-! A quantitative version of half-plane descent. The systole only has
to grow by a factor of two at each boundary move. -/
noncomputable section
namespace JSP1045.PinkGrowth
open Set Metric
open OAI.AlgebraicGeometry.ZilberPink.AG

variable (τ : ℝ) {u v : ℝ}

private lemma some_depth (h : 0 < u) : ∃ n : ℕ, τ ≤ 2^n * u := by
  obtain ⟨n,h'⟩ := pow_unbounded_of_one_lt (τ/u) (by norm_num : (1:ℝ)<2)
  exact ⟨n,((div_lt_iff₀ h).mp h').le⟩

def depth (h : 0 < u) : ℕ := Nat.find (some_depth τ h)

theorem depth_le (hu : 0 < u) (hv : 0 < v) (l : u ≤ v) : depth τ hv ≤ depth τ hu := by
  refine Nat.find_min' _ ((Nat.find_spec (some_depth τ hu)).trans ?_)
  exact mul_le_mul_of_nonneg_left l (by positivity)

theorem depth_lt (hu : 0 < u) (hv : 0 < v) (l : u < τ) (r : 2 * u ≤ v) :
    depth τ hv < depth τ hu := by
  have h : τ ≤ (2:ℝ)^(depth τ hu) * u := Nat.find_spec (some_depth τ hu)
  cases eq : depth τ hu with
  | zero => simp only [eq,pow_zero,one_mul] at h; exact (l.not_ge h).elim
  | succ n =>
    rw [eq,pow_succ,mul_assoc] at h
    exact Nat.lt_succ_of_le (Nat.find_min' _ (h.trans (mul_le_mul_of_nonneg_left r (by positivity))))

variable {X κ A : Type} {d : ℕ}
variable (F : A → (Fin d → ℂ) → Option κ → ℂ)
  (f : X → Option κ → ℂ) (size : X → ℝ)
variable [Fintype A] [Nonempty A] [Finite κ]

theorem descent_dim {S : Set (κ → ℂ)} {B ρ : ℝ} (hb : 1 ≤ B) (hr : 0 < ρ)
    (pos : ∀ x, 0 < size x)
    (hol : ∀ a i, AnalyticOnNhd ℂ (fun z => F a z i) (closedBall 0 2))
    (image : ∀ y ∈ S, ∃ x, f x none ≠ 0 ∧ ∀ i, f x (some i) = f x none * y i)
    (thick : ∀ x, τ ≤ size x → ∃ (a : A) (v : Fin d → ℂ) (s : ℂ),
      ‖v‖ ≤ 1 ∧ ‖s‖ ≤ B ∧ f x = s • F a v)
    (thin : ∀ x, size x < τ → ∃ r : ℂ → Option κ → ℂ, r 1 = f x ∧
      (∀ i, Slow (fun z => r z i)) ∧ ∀ t : ℝ, ∃ (y : X) (s : ℂ),
      2 * size x ≤ size y ∧ ‖s‖ ≤ B ∧ r (t * Complex.I) = s • f y)
    (large : ∀ a v, ‖v‖ ≤ 2 → ∃ (x : X) (s : ℂ), ρ ≤ size x ∧ ‖s‖ ≤ B ∧ F a v = s • f x) :
    dimZ S ≤ d := by
  let n x := depth τ (pos x)
  have bp := zero_le_one.trans hb
  apply step_dim F f n (fun x => B^(n x + 1)) hol image
  · intro x
    rcases le_or_gt τ (size x) with h|h
    · obtain ⟨a,v,s,hv,hs,e⟩ := thick x h
      exact .inl ⟨a,v,s,hv,hs.trans (by simpa using pow_le_pow_right₀ hb (show 1 ≤ n x + 1 by omega)),e⟩
    obtain ⟨r,e,h,ht⟩ := thin x h
    refine .inr ⟨r,e,h,fun t => ?_⟩
    obtain ⟨y,s,sy,hs,rfl'⟩ := ht t
    have pn : n y < n x := depth_lt τ _ _ (by assumption) sy
    refine ⟨y,s,pn,?_,rfl'⟩
    change ‖s‖ * B^(n y+1) ≤ B^(n x+1)
    rw [pow_succ B (n x),mul_comm _ B]
    exact mul_le_mul hs (pow_le_pow_right₀ hb pn) (by positivity) bp
  · refine ⟨B * B^(depth τ hr + 1),fun a v hv => ?_⟩
    obtain ⟨x,s,hs,hb',e⟩ := large a v hv
    exact ⟨x,s,mul_le_mul hb' (pow_le_pow_right₀ hb
      (Nat.succ_le_succ (depth_le τ _ _ hs))) (by positivity) bp,e⟩

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.descent_dim
