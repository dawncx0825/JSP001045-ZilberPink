import JSP1045.PinkGrowthFrame

/-! Half-plane descent with a natural-number depth. The direction and the next
point can vary independently on each boundary. Uniformity is needed only on
the finitely many doubled chart balls. -/
noncomputable section
namespace JSP1045.PinkGrowth
open Set Metric
open OAI.AlgebraicGeometry.ZilberPink.AG

variable {X κ A : Type} {d : ℕ}
variable (F : A → (Fin d → ℂ) → Option κ → ℂ)
  (f : X → Option κ → ℂ) (depth : X → ℕ) (cost : X → ℝ)

def Step (x : X) : Prop :=
  (∃ (a : A) (v : Fin d → ℂ) (s : ℂ), ‖v‖ ≤ 1 ∧ ‖s‖ ≤ cost x ∧ f x = s • F a v) ∨
  (∃ r : ℂ → Option κ → ℂ, r 1 = f x ∧ (∀ i, Slow (fun z => r z i)) ∧
    ∀ t : ℝ, ∃ (y : X) (s : ℂ), depth y < depth x ∧ ‖s‖ * cost y ≤ cost x ∧
      r (t * Complex.I) = s • f y)

theorem step_reach (h : ∀ x, Step F f depth cost x) (x : X) : Reach F (cost x) (f x) := by
  induction x using WellFounded.induction (measure depth).wf with
  | h x ih =>
    rcases h x with ⟨a,v,s,hv,hs,e⟩ | ⟨r,e,hr,hb⟩
    · rw [e]
      exact .localValue a v s hv hs
    · rw [← e]
      refine .ray r hr fun t => ?_
      obtain ⟨y,s,hy,hs,eq⟩ := hb t
      rw [eq]
      exact (ih y hy).scale s hs

variable [Fintype A] [Nonempty A] [Finite κ]

theorem step_dim {S : Set (κ → ℂ)}
    (hol : ∀ a i, AnalyticOnNhd ℂ (fun z => F a z i) (closedBall 0 2))
    (image : ∀ y ∈ S, ∃ x, f x none ≠ 0 ∧ ∀ i, f x (some i) = f x none * y i)
    (h : ∀ x, Step F f depth cost x)
    (bounded : ∃ M : ℝ, ∀ a v, ‖v‖ ≤ 2 →
      ∃ (x : X) (s : ℂ), ‖s‖ * cost x ≤ M ∧ F a v = s • f x) : dimZ S ≤ d := by
  obtain ⟨M,bnd⟩ := bounded
  obtain ⟨b,hb⟩ := pow_unbounded_of_one_lt M (show (1 : ℝ) < 2 by norm_num)
  refine frame_dim F hol ?_ b ?_
  · intro y hy
    obtain ⟨x,hx,e⟩ := image y hy
    exact ⟨_,_,step_reach F f depth cost h x,hx,e⟩
  · intro a v hv
    obtain ⟨x,s,hs,e⟩ := bnd a v hv
    rw [e]
    exact (step_reach F f depth cost h x).scale s (hs.trans hb.le)

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.step_dim
