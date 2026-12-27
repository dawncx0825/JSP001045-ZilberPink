import JSP1045.PinkGrowthThickCover
import JSP1045.PinkGrowthIsogeny
import JSP1045.PinkGrowthRetreat

/-! Real half-plane descent on any reductive Pink datum, regardless of
the centre or the number of simple factors. The representative set is
taken on the derived group, which acts transitively. -/
noncomputable section
namespace JSP1045.PinkGrowth
open OAI.AlgebraicGeometry.ZilberPink Pink
open OAI.NumberTheory.Transcendence Groups Set Matrix
open QGrp Hodge
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Matrix.Norms.Operator

variable {m : PointedDomain} {H : QGrp}

lemma adjoint_descent (c : H.AdjointReductive) {h : Hodge H}
    (w : h.PureWeights) (s : h.Frost) :
    ∃ (size : H.pts ℝ → ℝ) (τ M : ℝ) (K : Set H),
      (∀ g, 0 < size g) ∧ Continuous size ∧ IsCompact K ∧
      (∀ g, τ ≤ size g → ∃ k ∈ H.pts ℤ, k * g.val ∈ K) ∧
      (∀ g, size g < τ → Retreat size h M g) := by
  by_cases k : H.CompactType
  · exact ⟨fun _ => 1,1,0,H.pts ℝ,fun _ => one_pos,continuous_const,k,
      fun g _ => ⟨1,one_mem _,by rw [one_mul]; exact g.property⟩,
      fun _ h => (lt_irrefl _ h).elim⟩
  obtain ⟨ι,_,⟨b⟩⟩ := make_frame H
  obtain ⟨A⟩ := metric_of_weights w c.centerless ((frost_crest c).mp s).1
  obtain ⟨size,u⟩ := shortest_exists b A k
  obtain ⟨τ,ht,M,rays⟩ := recession_of_shortest b A k u
  obtain ⟨K,k,t⟩ := shortest_thick b A c u ht
  exact ⟨size,τ,M,K,u.2.1,u.1,k,t,rays⟩

theorem reductive_descent (r : m.P.Red) (N : m.Level) :
    ∃ (size : m.moves → ℝ) (τ M : ℝ) (K : Set m.moves),
      (∀ g, 0 < size g) ∧ Continuous size ∧ IsCompact K ∧
      (∀ g : m.moves, g.val ∈ commutator m.P → τ ≤ size g →
        ∃ k ∈ m.deck N, k.val ∈ commutator m.P ∧ k * g ∈ K) ∧
      (∀ g, size g < τ → DerivedRecession size M g) := by
  obtain ⟨R,a,ha⟩ := m.P.exists_adjoint
  let h := (m.h m.pt).map a
  have c := ha.crest m.D.conn r
  have w : h.PureWeights := ((m.D.varnish m.p).push a (k := h) (fun _ => rfl) ha.1).silver c.red
  have s : h.Frost := (m.D.frost m.p).push m.D.conn a (fun _ => rfl) ha.1
  obtain ⟨size,τ,M,C,pos,ct,k,t,d⟩ := adjoint_descent c w s
  obtain ⟨l⟩ := section_exists ha m.D.conn r
  obtain ⟨B,b⟩ := lift_retreat r ha l d
  let X := {g : m.moves // g.val ∈ commutator m.P ∧ τ ≤ size (push_real r a g)}
  obtain ⟨K,cK,cov⟩ := adjoint_cover r ha N (fun x : X => x.val.val) (fun x => x.property.1)
    k (fun x => t _ x.property.2)
  refine ⟨size ∘ push_real r a,τ,B,Subtype.val ⁻¹' K,fun g => pos _,
    ct.comp ((a.continuous.comp continuous_subtype_val).subtype_mk _),
    m.closed_moves.isClosedEmbedding_subtypeVal.isCompact_preimage cK,?_,b⟩
  intro g hg high
  obtain ⟨u,hu,du,e⟩ := cov ⟨g,hg,high⟩
  exact ⟨⟨u,m.Gamma_moves N hu⟩,hu,du,e⟩

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.reductive_descent
