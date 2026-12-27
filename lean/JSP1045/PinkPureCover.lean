import JSP1045.PinkPureStabilize
import Mathlib.Topology.Compactness.Lindelof

/-! Finite tests on the punctured part of a compact parameter set.
It suffices that the test functions extend analytically, even if they
all vanish on the omitted faces. -/

noncomputable section
namespace JSP1045.PinkBridge.ZeroTests
open Filter Topology Set Metric

variable {ι : Type} [Fintype ι] {x : ι → ℂ}
    {f : ℕ → (ι → ℂ) → ℂ} {C U : Set (ι → ℂ)}

theorem local_finite (h : ∀ᶠ y in 𝓝 x, ∀ i, AnalyticAt ℂ (f i) y) :
    ∃ n : ℕ, ∀ᶠ y in 𝓝 x, (∀ i < n, f i y = 0) → ∀ i, f i y = 0 := by
  obtain ⟨r,hr,a⟩ := nhds_basis_closedBall.mem_iff.mp h
  choose b hb using fun i => (isCompact_closedBall x r).exists_bound_of_continuousOn
    (f := f i) (fun y hy => ((a hy i).continuousAt).continuousWithinAt)
  let c (i) : ℂ := (|b i| + 1 : ℝ)
  have norm (i) : ‖c i‖ = |b i| + 1 := by
    rw [show c i = ((|b i| + 1 : ℝ) : ℂ) by rfl,Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have ne (i) : c i ≠ 0 := norm_pos_iff.mp (by rw [norm]; positivity)
  let F (i) (y) := f i y / c i
  have z : ∀ᶠ y in 𝓝 x, ∀ i, AnalyticAt ℂ (F i) y ∧ ‖F i y‖ ≤ 1 := by
    filter_upwards [closedBall_mem_nhds x hr] with y hy i
    refine ⟨(a hy i).div analyticAt_const (ne i),?_⟩
    unfold F
    rw [norm_div,norm,div_le_one (by positivity)]
    exact (hb i y hy).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  obtain ⟨n,w⟩ := uniform_zero z
  refine ⟨n,?_⟩
  filter_upwards [w] with y hy low i
  exact (div_eq_zero_iff.mp (hy (fun j hj => by simp [F,low j hj]) i)).resolve_right (ne i)

theorem compact_finite (k : IsCompact C) (h : ∀ x ∈ C, ∀ᶠ y in 𝓝 x, ∀ i, AnalyticAt ℂ (f i) y) :
    ∃ n : ℕ, ∀ y ∈ C, (∀ i < n, f i y = 0) → ∀ i, f i y = 0 := by
  let V (n : ℕ) := interior {y | (∀ i < n, f i y = 0) → ∀ i, f i y = 0}
  have mono : Monotone V := by
    intro i j e
    refine interior_mono ?_
    exact fun _ a b => a fun n hn => b n (hn.trans_le e)
  have cover : C ⊆ ⋃ n, V n := by
    intro y hy
    obtain ⟨n,p⟩ := local_finite (h y hy)
    exact mem_iUnion.mpr ⟨n,mem_interior_iff_mem_nhds.mpr p⟩
  obtain ⟨n,e⟩ := k.elim_directed_cover V (fun _ => isOpen_interior) cover mono.directed_le
  exact ⟨n,fun _ hy => interior_subset (e hy)⟩

theorem finite_nonzero {J : Type} {f : J → (ι → ℂ) → ℂ} (k : IsCompact C)
    (h : ∀ x ∈ C, ∀ᶠ y in 𝓝 x, ∀ i, AnalyticAt ℂ (f i) y)
    (sub : U ⊆ C) (cov : ∀ x ∈ U, ∃ i, f i x ≠ 0) :
    ∃ T : Finset J, ∀ x ∈ U, ∃ i ∈ T, f i x ≠ 0 := by
  classical
  rcases U.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · exact ⟨∅,by simp⟩
  have : Nonempty J := ⟨(cov x hx).choose⟩
  let V (i : J) := interior {y | f i y ≠ 0}
  have e : U ⊆ ⋃ i, V i := by
    intro y hy
    obtain ⟨i,hi⟩ := cov y hy
    exact mem_iUnion.mpr ⟨i,mem_interior_iff_mem_nhds.mpr
      (((h y (sub hy)).self_of_nhds i).continuousAt.eventually_ne hi)⟩
  have l : IsLindelof U := isLindelof_iff_isLindelof_univ.mpr isLindelof_univ
  obtain ⟨s,cs,se⟩ := l.elim_countable_subcover V (fun _ => isOpen_interior) e
  obtain ⟨a,ha⟩ := countable_iff_exists_subset_range.mp cs
  obtain ⟨n,b⟩ := compact_finite (f := f ∘ a) k
    (fun y hy => (h y hy).mono fun z hz i => hz (a i))
  refine ⟨(Finset.range n).image a,fun y hy => ?_⟩
  obtain ⟨i,hi,mem⟩ := mem_iUnion₂.mp (se hy)
  obtain ⟨j,rfl⟩ := ha hi
  by_contra! miss
  exact (show f (a j) y ≠ 0 from interior_subset mem)
    (b y (sub hy) (fun r hr => miss _ (Finset.mem_image.mpr ⟨r,Finset.mem_range.mpr hr,rfl⟩)) j)

end JSP1045.PinkBridge.ZeroTests
#print axioms JSP1045.PinkBridge.ZeroTests.finite_nonzero
