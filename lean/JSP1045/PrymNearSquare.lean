import JSP1045.PrymNearProbe

/-! Uniform small radii for square-zero monodromy differences,
without a genericity assumption on the one-parameter family. -/
noncomputable section
namespace JSP1045.Prym.Near
open Set Function Filter Topology
open OAI.NumberTheory.Transcendence Betti MumfordTate.M Milnor
open scoped unitInterval

variable {X : Type} [TopologicalSpace X] [T2Space X] {p : C(X,ℂ)} {N : Set X}

lemma small_spin {D : Set ℂ} (hd : D ∈ 𝓝 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, (ε : ℂ) ∈ D ∧ ∀ t, spin ε t ∈ D := by
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hd
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with ε he le
  have h (t : I) : spin ε t ∈ D :=
    sub (mem_ball_zero_iff.mpr ((norm_spin he t).trans_lt le))
  exact ⟨by simpa using h 0,h⟩

lemma small_radii {ι : Type} [Finite ι] {r : ι → ℝ} (hr : ∀ i, 0 < r i) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i, Real.sqrt ε < r i := by
  apply eventually_all.mpr
  intro i
  have h : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  exact h.eventually (gt_mem_nhds (hr i))

def Transport (p : C(X,ℂ)) (ε : ℝ) (T : H p ε →ₗ[ℚ] H p ε) : Prop :=
  ∀ x y, Track p ε x y ↔ T x = y

theorem Nodal.variation (h : Nodal p N) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ x y : H p ε, Track p ε x y → Track p ε (y-x) (y-x) := by
  have := h.finite.to_subtype
  obtain ⟨r,hr,j,eq,D,hd,test⟩ := h.detect
  filter_upwards [self_mem_nhdsWithin,small_radii hr,small_spin hd] with ε he hε hd
  intro x y tr
  exact track_const hd.1 hd.2 _ (lift_of_zero _ _
    (test _ hd.1 2 _ fun i => track_test (j i) (eq i) he (hε i) tr))

theorem Nodal.square (h : Nodal p N) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ T : H p ε →ₗ[ℚ] H p ε, Transport p ε T →
      (T - LinearMap.id).comp (T - LinearMap.id) = 0 := by
  filter_upwards [h.variation] with ε hl
  intro T ht
  apply LinearMap.ext
  intro x
  exact sub_eq_zero.mpr ((ht _ _).mp (hl x (T x) ((ht _ _).mpr rfl)))

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.Nodal.square
