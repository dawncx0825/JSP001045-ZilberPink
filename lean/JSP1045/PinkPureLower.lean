import JSP1045.PinkPureRotation
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Depth

/-! A uniform lower bound on compact parameter sets, including all
corner strata, using only finitely many rational translations. -/
noncomputable section
namespace JSP1045.PinkBridge.Rotation
open OAI.NumberTheory.Transcendence Analytic Filter Topology Set
open OAI.AlgebraicGeometry.ZilberPink.PurePeriod

variable {κ I : Type} [Fintype κ] [DecidableEq κ] {b c : Finset κ} {x : κ → ℂ}

def radius (b : Finset κ) (y : κ → ℂ) := ∏ i ∈ b, min ‖y i‖ 1

lemma radius_nn (b : Finset κ) (y : κ → ℂ) : 0 ≤ radius b y :=
  Finset.prod_nonneg fun i _ => le_min (norm_nonneg _) zero_le_one
lemma radius_le (b : Finset κ) (y : κ → ℂ) : radius b y ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => le_min (norm_nonneg _) zero_le_one) (fun _ _ => min_le_right ..)
lemma radius_pos (e : x ∈ away b) : 0 < radius b x :=
  Finset.prod_pos fun _ h => lt_min (norm_pos_iff.mpr (e _ h)) zero_lt_one

lemma radius_active (h : c ⊆ b) (y : κ → ℂ) : radius b y ≤ ‖∏ i ∈ c, y i‖ := by
  rw [norm_prod]
  exact (Finset.prod_le_prod_of_subset_of_le_one₀ (f := fun i => min ‖y i‖ 1) h
    (fun _ _ => le_min (norm_nonneg _) zero_le_one)
    (fun _ _ _ => min_le_right ..)).trans
    (Finset.prod_le_prod₀ (fun _ _ => le_min (norm_nonneg _) zero_le_one) fun _ _ => min_le_left ..)

variable {f : (κ → ℂ) → ℂ}

theorem local_lower (bc : c ⊆ b) (z : ∀ i ∈ c, x i = 0) (h : HolAt f x)
    (ne : ∃ᶠ y in 𝓝 x, f (dil x (mask c) y) ≠ 0) :
    ∃ (m : ℕ) (T : Finset (κ → ℚ)) (D : ℝ), 0 < D ∧ ∀ᶠ y in 𝓝 x,
      radius b y ^ m ≤ D * ∑ a ∈ T, ‖f (dil x (twist c a) y)‖ := by
  obtain ⟨m,T,w,hw,e⟩ := relation z h ne
  let D := 1 + ∑ a ∈ T, ‖w a x‖
  have p : 0 < D := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  refine ⟨m,T,D,p,?_⟩
  have n : ∀ᶠ y in 𝓝 x, ∀ a ∈ T, ‖w a y‖ < D :=
    T.eventually_all.mpr fun a ha => (hw a).continuousAt.norm.eventually
      (gt_mem_nhds (lt_add_of_pos_of_le zero_lt_one
        (Finset.single_le_sum (f := fun a => ‖w a x‖) (fun _ _ => norm_nonneg _) ha)))
  filter_upwards [n,e] with y hy a
  apply (pow_le_pow_left₀ (radius_nn _ _) (radius_active bc y) m).trans
  rw [← norm_pow,a,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hy i hi).le (norm_nonneg _)

lemma rotate_eq (z : ∀ i ∈ c, x i = 0) (a : κ → ℚ) (y) :
    dil x (twist c a) y = twist c a * y := by
  funext i
  by_cases h : i ∈ c
  · simp [dil,twist,z _ h]
  simp [dil,twist,h]

abbrev Draw (b : Finset κ) (I : Type) := I × {c // c ⊆ b} × (κ → ℚ)

def read (f : I → (κ → ℂ) → ℂ) (d : Draw b I) (y : κ → ℂ) :=
  f d.1 (twist d.2.1.val d.2.2 * y)

theorem point_lower [Finite I] {f : I → (κ → ℂ) → ℂ}
    (h : ∀ i, HolAt (f i) x)
    (ne : ∀ᶠ y in 𝓝[away b] x, ∃ i, f i y ≠ 0) :
    ∃ (m : ℕ) (T : Finset (Draw b I)) (D : ℝ), 0 < D ∧ ∀ᶠ y in 𝓝 x,
      radius b y ^ m ≤ D * ∑ a ∈ T, ‖read f a y‖ := by
  classical
  let c := b.filter (fun i => x i = 0)
  have e : c ⊆ b := Finset.filter_subset _ _
  have z : ∀ i ∈ c, x i = 0 := fun _ hi => (Finset.mem_filter.mp hi).2
  have t : Tendsto (dil x (mask c)) (𝓝[away b] x) (𝓝[away b] x) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa only [dil_self] using
        (dil_hol x (mask c)).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := away b))
    · filter_upwards [eventually_mem_nhdsWithin] with y hy i hi
      by_cases hz : x i = 0
      · simpa [dil,mask,c,hz,hi] using hy i hi
      simp [dil,mask,c,hz]
  have : NeBot (𝓝[away b] x) := (diag_tendsto b x).neBot
  have d : ∃ᶠ y in 𝓝 x, ∃ i, f i (dil x (mask c) y) ≠ 0 :=
    (t.eventually ne).frequently.filter_mono nhdsWithin_le_nhds
  obtain ⟨i,u⟩ := frequently_exists.mp d
  obtain ⟨m,T,D,p,w⟩ := local_lower e z (h i) u
  let emb : (κ → ℚ) ↪ Draw b I :=
    ⟨fun a => (i,⟨c,e⟩,a),fun a d h => congrArg (fun z : Draw b I => z.2.2) h⟩
  refine ⟨m,T.map emb,D,p,?_⟩
  filter_upwards [w] with y hy
  rw [Finset.sum_map]
  simp_rw [rotate_eq z] at hy
  exact hy

theorem lower [Finite I] {f : I → (κ → ℂ) → ℂ} {C : Set (κ → ℂ)}
    (k : IsCompact C) (h : ∀ x ∈ C, ∀ i, HolAt (f i) x)
    (ne : ∀ x ∈ C, ∀ᶠ y in 𝓝[away b] x, ∃ i, f i y ≠ 0) :
    ∃ (m : ℕ) (T : Finset (Draw b I)) (D : ℝ), 0 < D ∧ ∀ y ∈ C,
      radius b y ^ m ≤ D * ∑ a ∈ T, ‖read f a y‖ := by
  classical
  let V (a : ℕ × Finset (Draw b I) × ℝ) := interior
    {y | radius b y ^ a.1 ≤ max 1 a.2.2 * ∑ d ∈ a.2.1, ‖read f d y‖}
  have mono : Monotone V := by
    intro i j e
    apply interior_mono
    intro y hy
    exact (pow_le_pow_of_le_one (radius_nn b y) (radius_le b y) e.1).trans
      ((show _ ≤ _ from hy).trans (mul_le_mul (max_le_max le_rfl e.2.2)
        (Finset.sum_le_sum_of_subset_of_nonneg e.2.1 (fun _ _ _ => norm_nonneg _))
        (Finset.sum_nonneg fun _ _ => norm_nonneg _) (le_max_of_le_left zero_le_one)))
  have cover : C ⊆ ⋃ a, V a := by
    intro x hx
    obtain ⟨m,T,D,p,c⟩ := point_lower (h x hx) (ne x hx)
    refine mem_iUnion.mpr ⟨(m,T,D),mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [c] with y hy
    exact hy.trans (mul_le_mul_of_nonneg_right (le_max_right ..)
      (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  obtain ⟨a,c⟩ := k.elim_directed_cover V (fun _ => isOpen_interior) cover mono.directed_le
  exact ⟨a.1,a.2.1,max 1 a.2.2,lt_of_lt_of_le zero_lt_one (le_max_left ..),
    fun y hy => interior_subset (a := y) (c hy)⟩
end JSP1045.PinkBridge.Rotation
#print axioms JSP1045.PinkBridge.Rotation.lower
