import JSP1045.PinkGrowthBoundary
import JSP1045.PinkGrowthDilation
import JSP1045.PinkGrowthThickCover
import JSP1045.PinkPureFinite

/-! Growth on pure prime domains, uniformly over the choice of flag line.
The height is the systole of a single rational adjoint lattice. -/
noncomputable section
namespace JSP1045.PinkGrowth
open OAI.AlgebraicGeometry.ZilberPink Pink PurePeriod AG
open OAI.NumberTheory.Transcendence Analytic Set Groups
attribute [local instance 100] LieRing.ofAssociativeRing
open PointedDomain JSP1045.PinkBridge

variable {m : PointedDomain} {l : m.PureDomainData} {N : m.Level}
  {L : FlagLine l.directStage}

theorem prime_descent (p : m.Prime) (N : m.Level) (l : m.PureDomainData) :
    ∃ (size : m.moves → ℝ) (τ M : ℝ) (K : Set m.moves),
      (∀ g, 0 < size g) ∧ Continuous size ∧ IsCompact K ∧
      (∀ g, τ ≤ size g → ∃ k ∈ m.deck N, k * g ∈ K) ∧
      (∀ g, size g < τ → Nonempty (MatrixRay l.directStage size M g)) := by
  obtain ⟨ι,_,⟨b⟩⟩ := make_frame m.P
  obtain ⟨A⟩ := pure_metric (p.seed m.pt)
  have nc := (p.seed m.pt).noncompact
  obtain ⟨size,h⟩ := shortest_exists b A nc
  obtain ⟨τ,ht,M,ray⟩ := recession_of_shortest b A nc h
  obtain ⟨C,c,r⟩ := shortest_thick b A p.crest h ht
  let j (g : m.moves) : m.P.pts ℝ := ⟨g.val,p.moves_real g.property⟩
  let X := {g : m.moves // τ ≤ size (j g)}
  obtain ⟨K,k,t⟩ := finite_cover_vle (m.peak_arithmetic N).commensurable.vle'
    (fun x : X => x.val.val) c (fun x => r (j x.val) x.property)
  have cr (g : m.moves) (hg : size (j g) < τ) : Recession (size ∘ j) M g := by
    obtain ⟨H,E,e,d,a,b',u⟩ := ray _ hg
    refine ⟨H.val,E.val,m.D.stain.clear_le H.property,m.D.stain.clear_le E.property,
      congrArg Subtype.val e,d,a,b',fun t => ?_⟩
    exact u t _ rfl
  refine ⟨size ∘ j,τ,_,Subtype.val ⁻¹' K,fun g => h.2.1 (j g),
    h.1.comp (continuous_subtype_val.subtype_mk _),
    m.closed_moves.isClosedEmbedding_subtypeVal.isCompact_preimage k,?_,
    fun g hg => (cr g hg).ray l⟩
  intro g hg
  obtain ⟨u,hu,o⟩ := t ⟨g,hg⟩
  exact ⟨⟨u,m.Gamma_moves N hu⟩,hu,o⟩

theorem prime_dim {C : Set m.dom} {d : ℕ}
    (p : m.Prime) (F : FormSystem L (m.deck N)) (h : HasDim m.pt d)
    (nonzero : ∀ x ∈ C, ∃ j, (F.f j).val x ≠ 0) :
    dimZ (F.map '' C) ≤ d := by
  obtain ⟨size,τ,M,K,pos,ct,k,r,ray⟩ := prime_descent p N l
  exact project_dim F h nonzero pos ct K k r ray

theorem prime_finite (p : m.Prime) (N : m.Level) (L : FlagLine l.directStage) :
    FiniteDimensional ℂ (L.formSpace (m.deck N)) := by
  have := m.manifold
  have h : HasDim m.pt (cdim m.pt) := hasDim_iff.mpr rfl
  obtain ⟨size,τ,M,K,pos,ct,k,r,ray⟩ := prime_descent p N l
  obtain ⟨B,b⟩ := MatrixRay.for_line L M
  obtain ⟨A,_,_,M',ρ,m',b',p',⟨atlas⟩⟩ := bounded_charts h L (m.deck N) pos ct K k r B
  apply atlas.finite m' p' pos
  intro g hg
  obtain ⟨w⟩ := b (ray g hg).some
  exact ⟨{ w with boundary := fun t => (w.boundary t).trans b' }⟩

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.prime_descent
#print axioms JSP1045.PinkGrowth.prime_dim
#print axioms JSP1045.PinkGrowth.prime_finite
