import JSP1045.PinkJacobiTravel
import JSP1045.PinkGrowthFrame

/-! The vertical step has locally bounded cost and is used once.
Horizontal steps strictly decrease a height at the boundary. -/
noncomputable section
namespace JSP1045.Jacobi
open JSP1045.PinkGrowth Set Filter Topology
structure Reduction (X : Type) [TopologicalSpace X] where
  K : Set X
  compact : IsCompact K
  real : Set X
  vert : X → ℂ → X
  start : ∀ x, vert x 1 = x
  boundary : ∀ x (t : ℝ), vert x (t * Complex.I) ∈ real
  n : X → ℕ
  bounded : ∀ x, ∃ N, ∀ᶠ y in 𝓝 x, n y ≤ N
  keep : ∀ x (t : ℝ), n (vert x (t * Complex.I)) ≤ n x
  horiz : X → ℂ → X
  one : ∀ x ∈ real, n x ≠ 0 → horiz x 1 = x
  down : ∀ x ∈ real, n x ≠ 0 → ∀ t : ℝ,
    horiz x (t * Complex.I) ∈ real ∧ n (horiz x (t * Complex.I)) < n x
  fold : X → X
  hit : ∀ x ∈ real, n x = 0 → fold x ∈ K

variable {X κ A I : Type} [TopologicalSpace X] {d : ℕ}
def weighted (v : X → I → ℂ) (w : X → ℝ) (x : X) := (w x : ℂ) • v x

structure ControlData (D : Reduction X) (u : X → I → ℂ) (w : X → ℝ) : Prop where
  pos : ∀ x, 0 < w x
  bottom : ∀ x ∈ D.real, D.n x = 0 → ∃ s : ℂ, ‖s‖ ≤ 1 ∧
    weighted u w x = s • weighted u w (D.fold x)
  horiz : ∃ B : ℝ, 1 ≤ B ∧ ∀ x ∈ D.real, D.n x ≠ 0 → Travel u w (D.horiz x) B
  vert : ∀ x, ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ y in 𝓝 x, Travel u w (D.vert y) B

variable {D : Reduction X} {u : X → Option κ → ℂ} {w : X → ℝ} {p : ℂ → X}
  {F : A → (Fin d → ℂ) → Option κ → ℂ} {M B T : ℝ}

theorem travel_reach (h : Travel u w p B) (hw : ∀ x, 0 < w x) (m : 0 ≤ M)
    (hb : B*M ≤ T) (e : ∀ t : ℝ, Reach F M (weighted u w (p (t * Complex.I)))) :
    Reach F T (weighted u w (p 1)) := by
  obtain ⟨r,s,a,b⟩ := h.normalized hw
  unfold weighted
  rw [← s]
  refine .ray r a (fun t => ?_)
  obtain ⟨c,hc,k⟩ := b t
  rw [k]
  exact (e t).scale c ((mul_le_mul_of_nonneg_right hc m).trans hb)

lemma reach_mono {v} (r : Reach F M v) (le : M ≤ T) : Reach F T v := by
  simpa only [one_smul] using r.scale 1 (by simpa using le : ‖(1:ℂ)‖ * M ≤ T)

theorem ControlData.local_reach (h : ControlData D u w) (m : 0 ≤ M)
    (c : ∀ x ∈ D.K, Reach F M (weighted u w x)) (x : X) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ y in 𝓝 x, Reach F L (weighted u w y) := by
  obtain ⟨R,r,hh⟩ := h.horiz
  have rp : 0 ≤ R := zero_le_one.trans r
  have onReal (N : ℕ) (z : X) (hz : z ∈ D.real) (hn : D.n z ≤ N) :
      Reach F (R^N * M) (weighted u w z) := by
    induction N generalizing z with
    | zero =>
      have e := Nat.eq_zero_of_le_zero hn
      obtain ⟨s,hs,f⟩ := h.bottom z hz e
      rw [f,pow_zero]
      exact (c _ (D.hit z hz e)).scale _ (mul_le_mul_of_nonneg_right hs m)
    | succ N ih =>
      by_cases e : D.n z = 0
      · exact reach_mono (ih z hz (by omega)) (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ r (Nat.le_succ _)) m)
      have q : Reach F (R^(N+1)*M) (weighted u w (D.horiz z 1)) := by
        refine travel_reach (hh z hz e) h.pos (mul_nonneg (pow_nonneg rp N) m)
          (by rw [pow_succ',mul_assoc]) (fun t => ?_)
        obtain ⟨b,l⟩ := D.down z hz e t
        exact ih _ b (by omega)
      rwa [D.one z hz e] at q
  obtain ⟨N,n⟩ := D.bounded x
  obtain ⟨C,b,v⟩ := h.vert x
  have nn := mul_nonneg (pow_nonneg rp N) m
  refine ⟨C*(R^N*M),mul_nonneg (zero_le_one.trans b) nn,?_⟩
  filter_upwards [n,v] with y hy vy
  simpa only [D.start] using travel_reach vy h.pos nn le_rfl
    (fun t => onReal N _ (D.boundary y t) ((D.keep y t).trans hy))

end JSP1045.Jacobi
#print axioms JSP1045.Jacobi.ControlData.local_reach
