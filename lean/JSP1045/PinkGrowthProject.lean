import JSP1045.PinkGrowthCompact
import JSP1045.PinkGrowthMatrix
import JSP1045.PinkPureSystems

/-! A single geometric descent criterion suffices for every finite projective
evaluation, independently of the choice of automorphic line and weight. -/
noncomputable section
namespace JSP1045.PinkGrowth
open OAI.AlgebraicGeometry.ZilberPink Pink PurePeriod AG
open OAI.NumberTheory.Transcendence Analytic Set
open JSP1045.PinkBridge

variable {s : PureDomain} {L : FlagLine s} {Γ : Subgroup s.G} {d : ℕ}
  {C : Set s.D} {τ M : ℝ} {size : s.G → ℝ}

theorem project_dim (F : FormSystem L Γ) (h : HasDim s.o d)
    (nonzero : ∀ x ∈ C, ∃ j, (F.f j).val x ≠ 0)
    (pos : ∀ g, 0 < size g) (ct : Continuous size)
    (K : Set s.G) (compact : IsCompact K)
    (cover : ∀ g, τ ≤ size g → ∃ k ∈ Γ, k * g ∈ K)
    (rays : ∀ g, size g < τ → Nonempty (MatrixRay s size M g)) :
    dimZ (F.map '' C) ≤ d := by
  obtain ⟨B,b⟩ := MatrixRay.for_line L M
  exact F.dimZ_bound nonzero fun j => compact_dim (F.chart j) h pos ct K compact cover
    (B := B) fun g hg => b (rays g hg).some

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.project_dim
