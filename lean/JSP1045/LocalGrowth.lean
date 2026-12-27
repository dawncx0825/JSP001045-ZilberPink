import OAI.NumberTheory.Transcendence.Geo.SA.WedgeGrowth
import OAI.NumberTheory.Transcendence.Geo.SA.Quantifier
import OAI.NumberTheory.Transcendence.Eff.QE
import Mathlib.Analysis.Calculus.MeanValue

/-
SPDX-License-Identifier: Apache-2.0
The first two lemmas adapt OpenAI/math (OpenAI and contributors),
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/
OAI/AlgebraicGeometry/ZilberPink/FlagGeneration/LineCohomology/SemialgebraicGrowth.lean.
We use the underlying real quantifier elimination theorem directly.
-/

/-! Local semialgebraic certificates for estimates on integrals. -/
noncomputable section
namespace JSP1045.PanelGrowth
open _root_.Topology Filter Set
open OAI.NumberTheory.Transcendence Geo

private lemma polynomialGrowth_eventually (f : ℝ → ℝ) (s : SA Set.univ f) :
    ∃ n : ℕ, ∀ᶠ x in atTop, f x < x^n := by
  have : SA.QE := @Effective.DNF.assemblyStepQE Effective.EffQE.assemblyStep
  have e := OAI.NumberTheory.Transcendence.Geo.SA.eventually_wedge_growth (y := fun z (_ : Unit) => z)
    (fun _ => MeromorphicAt.id _) (f := fun v => f ‖v ()‖⁻¹)
    (s.comp (by sadef))
  obtain ⟨b,nb,n,g⟩ := (dense_of_mem_residual e).inter_open_nonempty
    (({0}ᶜ : Set ℂ)) isClosed_singleton.isOpen_compl ⟨1,one_ne_zero⟩
  have r := norm_pos_iff.mpr (show b ≠ 0 from nb)
  have t : Tendsto (fun x : ℝ => (x*‖b‖)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_id.atTop_mul_const r)
  refine ⟨n+1, ?_⟩
  rw [OAI.Analysis.wedgeFilter,eventually_map] at g
  filter_upwards [eventually_gt_atTop (2:ℝ),
    (t.prodMk (tendsto_const_nhds (x := b))).eventually g] with x h m
  have p : 0 < x := by linarith
  rw [norm_smul,Real.norm_of_nonneg (by positivity),mul_inv, mul_assoc,
    inv_mul_cancel₀ r.ne',mul_one,inv_inv, inv_pow,
    inv_mul_le_iff₀ (pow_pos p n)] at m
  exact lt_of_le_of_lt ((Real.le_norm_self _).trans m)
    (by rw [pow_succ]; exact mul_lt_mul_of_pos_left h (by positivity))

private lemma polynomialGrowth (R : ℝ × ℝ → Prop) (s : SA Set.univ R) (existsR : ∀ x, ∃ y, R (x,y))
    (mono : ∀ {x x' y y'}, x' ≤ x → y ≤ y' → R (x,y) → R (x',y')) :
    ∃ n : ℕ, ∀ x, 2 ≤ x → R (x,x^n) := by
  let S x := {y | R (x,y) ∧ 0 ≤ y}
  let f x := sInf (S x)
  have g x : IsGLB (S x) (f x) := by
    obtain ⟨y,h⟩ := existsR x
    exact isGLB_csInf ⟨_,mono le_rfl (le_max_left _ _) h, le_max_right _ _⟩
      ⟨0, fun _ m => m.2⟩
  have sf : SA Set.univ f := by
    have d : SA Set.univ (fun z : ℝ × ℝ =>
        (∀ y, R (z.1,y) ∧ 0 ≤ y → z.2 ≤ y) ∧
        (∀ k, (∀ y, R (z.1,y) ∧ 0 ≤ y → k ≤ y) → k ≤ z.2)) := by sadef
    change SA _ (fun z : ℝ × ℝ => IsGLB (S z.1) z.2) at d
    exact SA.graph_iff.mpr (d.congr' fun ⟨x,y⟩ =>
      ⟨fun h => (g x).unique h, fun e => e ▸ g x⟩)
  obtain ⟨n,h⟩ := polynomialGrowth_eventually _ sf
  obtain ⟨a,k⟩ := eventually_atTop.mp h
  obtain ⟨m,l⟩ := pow_unbounded_of_one_lt a one_lt_two
  refine ⟨(m+1)*n, fun x p => ?_⟩
  have o := (show (1:ℝ) ≤ 2 from one_le_two).trans p
  have q : x ≤ x^(m+1) := by simpa using pow_le_pow_right₀ o (Nat.succ_le_succ (Nat.zero_le m))
  have r : a ≤ x^(m+1) := l.le.trans
    ((pow_le_pow_left₀ (by norm_num) p m).trans (pow_le_pow_right₀ o (Nat.le_succ _)))
  obtain ⟨y,ym,-,ly⟩ := (g _).exists_between (k _ r)
  rw [pow_mul]
  exact mono q ly.le ym.1

variable {T : Type} [SACoord T] [SAObject univ T] [TopologicalSpace T]

/-- A semialgebraic relation allowing bounds to be chosen locally, with no
specified global exponent. Parameters for a witnessing path may be hidden
by an existential quantifier. -/
structure LocalCost (R : T × ℝ → Prop) : Prop where
  sa : SA univ R
  monotone {x : T} {u v : ℝ} : u ≤ v → R (x,u) → R (x,v)
  near (x : T) : ∃ u, ∀ᶠ y in 𝓝 x, R (y,u)

variable {R : T × ℝ → Prop}

omit [SACoord T] [SAObject univ T] in
private theorem compact_cost (mono : ∀ {x : T} {u v : ℝ}, u ≤ v → R (x,u) → R (x,v))
    (near : ∀ x, ∃ u, ∀ᶠ y in 𝓝 x, R (y,u)) {K : Set T} (k : IsCompact K) :
    ∀ᶠ H in atTop, ∀ x ∈ K, R (x,H) := by
  refine k.induction_on (p := fun A => ∀ᶠ H in atTop, ∀ x ∈ A, R (x,H))
    (by simp)
    (fun _ _ s h => h.mono fun _ a x m => a x (s m))
    (fun _ _ h g => (h.and g).mono fun _ a x m => m.elim (a.1 x) (a.2 x))
    (fun x _ => ?_)
  obtain ⟨u,h⟩ := near x
  exact ⟨_,nhdsWithin_le_nhds h,(eventually_ge_atTop u).mono fun _ l _ a => mono l a⟩

theorem LocalCost.global (h : LocalCost R) {b : T → ℝ} (sb : SA univ b)
    (bpos : ∀ x, 2 ≤ b x) (cp : ∀ t, IsCompact {x | b x ≤ t}) :
    ∃ n : ℕ, ∀ x, R (x,b x ^ n) := by
  have sr := h.sa
  refine (polynomialGrowth (fun z => ∀ x, b x ≤ z.1 → R (x,z.2)) ?_ ?_ ?_).imp
    fun n e x => e (b x) (bpos x) x le_rfl
  · sadef
  · intro t
    exact (compact_cost h.monotone h.near (cp t)).exists
  · intro x x' u v hx hu w y hy
    exact h.monotone hu (w y (hy.trans hx))

/-- One piece of a path, integrated in an affine chart. The two factors
are a coefficient of the one-form and a coordinate velocity. -/
structure Segment (a : ℂ) (K : ℝ) : Prop where
  witness : ∃ f g v : ℝ → ℂ, a = f 1 - f 0 ∧
    (∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (g t * v t) (Icc (0:ℝ) 1) t) ∧
    (∀ t ∈ Ico (0:ℝ) 1, ‖g t‖ ≤ K ∧ ‖v t‖ ≤ K)

theorem Segment.bound {a : ℂ} {K : ℝ} (h : Segment a K) : ‖a‖ ≤ K^2 := by
  obtain ⟨f,g,v,rfl,hf,hg⟩ := h.witness
  apply norm_image_sub_le_of_norm_deriv_le_segment_01' hf
  intro t ht
  have p := hg t ht
  rw [norm_mul,pow_two]
  exact mul_le_mul p.1 p.2 (norm_nonneg _) ((norm_nonneg _).trans p.1)

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.LocalCost.global
#print axioms JSP1045.PanelGrowth.Segment.bound
