import JSP1045.PinkGrowthFamily
import JSP1045.PinkGrowthLocal

/-! The compact core supplies all the local tests used by the dimension
argument. No bound on the number of charts is necessary. -/
noncomputable section
namespace JSP1045.PinkGrowth
open OAI.AlgebraicGeometry.ZilberPink Pink PurePeriod AG
open OAI.NumberTheory.Transcendence Analytic Matrix Set Metric Filter Topology
open scoped Matrix.Norms.Operator
open JSP1045.PinkBridge.FormList

variable {s : PureDomain} {L : FlagLine s} {Γ : Subgroup s.G} {A : Type} {d : ℕ}
variable {size : s.G → ℝ} {τ B : ℝ}

theorem bounded_charts (h : HasDim s.o d) (L : FlagLine s) (Γ : Subgroup s.G)
    (pos : ∀ g, 0 < size g) (ct : Continuous size)
    (K : Set s.G) (compact : IsCompact K)
    (cover : ∀ g, τ ≤ size g → ∃ k ∈ Γ, k * g ∈ K) (M₀ : ℝ) :
    ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A) (B ρ : ℝ), 1 ≤ B ∧ M₀ ≤ B ∧
      0 < ρ ∧ Nonempty (Charts L Γ A d size τ B ρ) := by
  classical
  choose a i C ha hc using near_chart h L
  let U (g : s.G) := interior {k : s.G | ∃ v, ‖v‖ ≤ 1 ∧ k • s.o = a g v ∧
    1 ≤ C g * ‖spark L k (i g)‖}
  have cv : insert 1 K ⊆ ⋃ g, U g := fun g _ =>
    mem_iUnion.mpr ⟨g, mem_interior_iff_mem_nhds.mpr (hc g)⟩
  obtain ⟨t,ht⟩ := (compact.insert 1).elim_finite_subcover U (fun _ => isOpen_interior) cv
  obtain ⟨g,hg,-⟩ := mem_iUnion₂.mp (ht (mem_insert 1 K))
  have : Nonempty (↥t) := ⟨⟨g,hg⟩⟩
  obtain ⟨M,hm⟩ := (t.finite_toSet.image C).bddAbove
  have cm (g : t) : C g.val ≤ M := hm (mem_image_of_mem _ g.property)
  let Z := {k : s.G | ‖s.r k‖ ≤ M ∧ ‖s.r k⁻¹‖ ≤ M}
  have lift (g : t) (z : Cn d) (hz : ‖z‖ ≤ 2) : s.move (a g.val z) ∈ Z := by
    have m := (ha _ z hz).2.trans (cm g)
    exact ⟨(s.norm_le_size _).trans m,(s.norm_le_size _).trans (by rw [s.size_inv]; exact m)⟩
  have zn : Z.Nonempty := ⟨_,lift ⟨g,hg⟩ 0 (by simp)⟩
  have kz : IsCompact Z := s.compact M
  obtain ⟨k,-,min⟩ := kz.exists_isMinOn zn ct.continuousOn
  obtain ⟨l,-,mx⟩ := kz.exists_isMaxOn zn (spark_continuous L).norm.continuousOn
  let B := max (max 1 M₀) (max M ‖spark L l‖)
  refine ⟨t,inferInstance,inferInstance,B,size k,le_max_of_le_left (le_max_left ..),
    le_max_of_le_left (le_max_right ..),pos _,⟨⟨fun g => a g.val,fun g => i g.val,
      fun g z hz => (ha _ z hz).1,?_,?_⟩⟩⟩
  · intro w hw
    obtain ⟨r,hr,er⟩ := cover w hw
    obtain ⟨g,hg,hU⟩ := mem_iUnion₂.mp (ht (mem_insert_of_mem 1 er))
    obtain ⟨v,hv,e,b⟩ := interior_subset hU
    exact ⟨⟨g,hg⟩,v,r,hv,hr,e,b.trans (mul_le_mul_of_nonneg_right
      ((cm ⟨g,hg⟩).trans (le_max_of_le_right (le_max_left ..))) (norm_nonneg _))⟩
  · intro g z hz
    have m := lift g z hz
    exact ⟨_,min m,s.move_o _,((norm_le_pi_norm _ _).trans (mx m)).trans
      (le_max_of_le_right (le_max_right ..))⟩

theorem compact_dim {κ : Type} [Finite κ] (u : Family L Γ κ)
    (h : HasDim s.o d) (pos : ∀ g, 0 < size g) (ct : Continuous size)
    (K : Set s.G) (compact : IsCompact K)
    (cover : ∀ g, τ ≤ size g → ∃ k ∈ Γ, k * g ∈ K)
    (rays : ∀ g, size g < τ → Nonempty (Ray L size B g)) :
    dimZ (u.eval '' {x | u.g.val x ≠ 0}) ≤ d := by
  obtain ⟨A,_,_,M,ρ,m,b,p,⟨atlas⟩⟩ := bounded_charts h L Γ pos ct K compact cover B
  apply family_dim u atlas m p pos
  intro g hg
  obtain ⟨r⟩ := rays g hg
  exact ⟨{ r with boundary := fun t => (r.boundary t).trans b }⟩

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.compact_dim
