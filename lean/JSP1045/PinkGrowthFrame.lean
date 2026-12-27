import JSP1045.PinkGrowthRay
import JSP1045.PinkGrowthDimension

/-! Projective coordinates obtained from finitely many local frames and
polynomially bounded holomorphic rays to their small balls. -/
noncomputable section
namespace JSP1045.PinkGrowth
open Set Metric
open OAI.AlgebraicGeometry.ZilberPink.AG

variable {κ A : Type} {d k : ℕ}

def mon (e : Fin (d+1) → κ) (j : Box d k) (u : Option κ → ℂ) :=
  ∏ i, u (some (e i)) ^ (j i).val * u none ^ (k - (j i).val)

def test (e : Fin (d+1) → κ) (c : Box d k → ℂ) (u : Option κ → ℂ) :=
  ∑ j, c j * mon e j u

lemma test_eq (e : Fin (d+1) → κ) (c : Box d k → ℂ)
    (u : Option κ → ℂ) (x : κ → ℂ) (h : ∀ i, u (some i) = u none * x i) :
    test e c u = u none ^ (k * (d+1)) * evaluate c (x ∘ e) := by
  unfold test evaluate
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have ec : (u none ^ k) ^ (d+1) = ∏ _i : Fin (d+1), u none ^ k := by simp
  rw [mul_left_comm _ (c j),pow_mul,ec,mon,← Finset.prod_mul_distrib]
  apply congrArg (c j * ·)
  exact Finset.prod_congr rfl fun i _ => by
    rw [h,mul_pow,mul_right_comm,← pow_add,Nat.add_sub_of_le (j i).isLt.le]; rfl

lemma test_smul (e : Fin (d+1) → κ) (c : Box d k → ℂ)
    (u : Option κ → ℂ) (t : ℂ) :
    test e c (t • u) = t ^ (k * (d+1)) * test e c u := by
  unfold test
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm _ (c j), pow_mul]
  have ec : (t ^ k) ^ (d+1) = ∏ _i : Fin (d+1), t ^ k := by simp
  rw [ec,mon,mon,← Finset.prod_mul_distrib]
  apply congrArg (c j * ·)
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow]
  rw [mul_mul_mul_comm,← pow_add,Nat.add_sub_of_le (j i).isLt.le]

lemma test_slow (e : Fin (d+1) → κ) (c : Box d k → ℂ) (r : ℂ → Option κ → ℂ)
    (hr : ∀ i, Slow (fun z => r z i)) : Slow (fun z => test e c (r z)) := by
  refine Slow.sum _ fun j => (Slow.const (c j)).mul ?_
  exact Slow.prod _ fun i => ((hr _).pow _).mul ((hr _).pow _)

variable (F : A → (Fin d → ℂ) → Option κ → ℂ)

/-- Closure of small chart values by half-plane extension. Depth may vary
along the boundary. Only the factors at the leaves need a common bound. -/
inductive Reach (F : A → (Fin d → ℂ) → Option κ → ℂ) (B : ℝ) : (Option κ → ℂ) → Prop where
  | localValue (a : A) (v : Fin d → ℂ) (s : ℂ) (hv : ‖v‖ ≤ 1) (hs : ‖s‖ ≤ B) :
      Reach F B (s • F a v)
  | ray (r : ℂ → Option κ → ℂ) (hr : ∀ i, Slow (fun z => r z i))
      (hb : ∀ t : ℝ, Reach F B (r (t * Complex.I))) : Reach F B (r 1)

theorem Reach.scale {F : A → (Fin d → ℂ) → Option κ → ℂ} {B C : ℝ} {u}
    (r : Reach F B u) (s : ℂ) (hs : ‖s‖ * B ≤ C) : Reach F C (s • u) := by
  induction r with
  | localValue a v b hv hb =>
    rw [smul_smul]
    exact .localValue a v _ hv (by rw [norm_mul]; exact (mul_le_mul_of_nonneg_left hb (norm_nonneg s)).trans hs)
  | ray r hr _ ih =>
    exact .ray (fun z => s • r z) (fun i => (Slow.const s).mul (hr i)) ih

theorem ray_bound (e : Fin (d+1) → κ) (c : Box d k → ℂ)
    {M B : ℝ} (h : ∀ a v, ‖v‖ ≤ 1 → ‖test e c (F a v)‖ ≤ M)
    {u} (r : Reach F B u) : ‖test e c u‖ ≤ B ^ (k * (d+1)) * M := by
  induction r with
  | localValue a v s hv hs =>
    rw [test_smul,norm_mul,norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hs _) (h a v hv)
      (norm_nonneg _) (pow_nonneg ((norm_nonneg _).trans hs) _)
  | ray r hr _ ih => exact (test_slow e c r hr).max ih

variable [Fintype A] [Nonempty A]

theorem chart_maximum {f : A → (Fin d → ℂ) → ℂ}
    (h : ∀ a, AnalyticOnNhd ℂ (f a) (closedBall 0 2)) :
    ∃ a v, ‖v‖ ≤ 1 ∧ ∀ a' v', ‖v'‖ ≤ 1 → ‖f a' v'‖ ≤ ‖f a v‖ := by
  have m (a : A) : ∃ v ∈ closedBall (0 : Fin d → ℂ) 1, IsMaxOn
      (fun z => ‖f a z‖) (closedBall 0 1) v :=
    (isCompact_closedBall ..).exists_isMaxOn ⟨0,by simp⟩
      (((h a).continuousOn.mono (closedBall_subset_closedBall (by norm_num))).norm)
  choose v hv hi using m
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ (fun a => ‖f a (v a)‖)
    Finset.univ_nonempty
  exact ⟨a,v a,by simpa using hv a,fun a' v' hv' =>
    (hi a' (show v' ∈ closedBall 0 1 by simpa using hv')).trans (ha a' (Finset.mem_univ _))⟩

variable [Finite κ]

theorem frame_dim {s : Set (κ → ℂ)}
    (hol : ∀ a i, AnalyticOnNhd ℂ (fun z => F a z i) (closedBall 0 2))
    (cover : ∀ x ∈ s, ∃ (B : ℝ) (u : Option κ → ℂ), Reach F B u ∧
      u none ≠ 0 ∧ ∀ i, u (some i) = u none * x i)
    (b : ℕ) (large : ∀ a v, ‖v‖ ≤ 2 → Reach F (2^b) (F a v)) : dimZ s ≤ d := by
  apply Growth.dim_le
  intro e
  let f (k : ℕ) (j : Box d k) (a : A) (v : Fin d → ℂ) := mon e j (F a v)
  have an (k : ℕ) (j : Box d k) (a : A) :
      AnalyticOnNhd ℂ (f k j a) (closedBall 0 2) := by
    intro v hv
    exact Finset.univ.analyticAt_fun_prod fun i _ =>
      ((hol a _ v hv).pow _).mul ((hol a _ v hv).pow _)
  refine ⟨A,inferInstance,b * (d+1),f,fun k _ => an k,?_⟩
  rintro k _ c ⟨x,hx,ne⟩
  have an' (a : A) : AnalyticOnNhd ℂ (fun v => test e c (F a v)) (closedBall 0 2) :=
    fun v hv => Finset.univ.analyticAt_fun_sum fun j _ => analyticAt_const.mul (an k j a v hv)
  obtain ⟨a,v,hv,M⟩ := chart_maximum an'
  have pos : 0 < ‖test e c (F a v)‖ := by
    obtain ⟨B,u,r,t,eq⟩ := cover x hx
    have z := ray_bound F e c M r
    have p : test e c u ≠ 0 := by
      rw [test_eq e c u x eq]; exact mul_ne_zero (pow_ne_zero _ t) ne
    exact lt_of_le_of_ne (norm_nonneg _) (fun w => (norm_pos_iff.mpr p).not_ge
      (by rwa [← w,mul_zero] at z))
  refine ⟨a,v,hv,pos,fun z hz => ?_⟩
  have zv : ‖z • v‖ ≤ 2 := by
    rw [norm_smul,hz]
    exact mul_le_of_le_one_right (by norm_num) hv
  have le := ray_bound F e c M (large a _ zv)
  rw [← pow_mul, Nat.mul_comm k (d+1), ← Nat.mul_assoc] at le
  exact le

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.frame_dim
