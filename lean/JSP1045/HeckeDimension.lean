import JSP1045.HeckeUnion
import JSP1045.HeckeComponents
import JSP1045.MixedComponentCoverSystem
import JSP1045.MixedSpecialDimensions
import OAI.AlgebraicGeometry.ZilberPink.Pink.WeightReality

/-! A Hecke image of a subdatum has equidimensional component images.
We compute their common dimension in the negative adjoint weight spaces.
The identification of the lane and the Hecke image follows OpenAI/math,
Pink.ComponentCoverSystem and Pink.SpecialCheck (Apache-2.0). -/
noncomputable section
set_option maxHeartbeats 410000
namespace JSP1045.Hecke
open OAI.AlgebraicGeometry.ZilberPink AG Pink
open OAI.NumberTheory.Transcendence Groups Set Module
open PointedDomain
attribute [local instance 100] LieRing.ofAssociativeRing
variable (s : Pink.System) {D : Datum} {K : D.Level}

lemma same_dimension (E : Datum) (x y : E.X) :
    finrank ℂ (E.h x).night = finrank ℂ (E.h y).night := by
  obtain ⟨g,rfl⟩ := E.transitive x y
  have eq : (E.h x).night.map (E.P.adTorch.act g.val) = (E.h (g • x)).night :=
    E.P.adTorch.conj_part (h := E.h x) (k := E.h (g • x)) (g := g.val) (E.equivariant g x) (fun i => i.1 < 0)
  rw [← eq]
  exact (Submodule.equivMapOfInjective _ (E.P.adTorch.bijective g.val).1 _).finrank_eq

lemma lane_dimension (m n : PointedDomain) (L : m.Level) (a : m.P.af)
    (f : n.Hom m) (h : f.Emb) :
    dimZ (range (s.lane m L a ∘ f.onDom)) = finrank ℂ (n.D.h n.p).night := by
  obtain ⟨i,p,e⟩ := s.exists_lane_pane m L a
  let q := m.chunk s (L.turn a)
  have eq : i '' q.camp f = range (s.lane m L a ∘ f.onDom) := by
    rw [QuotientComponent.camp,← range_comp,← e]
    rfl
  rw [← eq,p.closed.imm.dimZ_image]
  exact QuotientComponent.dim_camp (p := q) (i := f) h n.pt

lemma dimension_at (e : FromSub D K) (b : e.D.P.af) (x : e.D.X) :
    dimZ (e.map s '' connectedComponent ((s.S e.D e.K).proj b x)) =
      finrank ℂ (e.D.h x).night := by
  let n : PointedDomain := ⟨e.D,x⟩
  let m : PointedDomain := ⟨D,e.f.map x⟩
  let f : n.Hom m := e.f.toPointedDomain n.pt mem_connectedComponent
  have eq : e.map s ∘ (s.S e.D e.K).proj b =
      (s.S D K).proj (e.f.φ.af b * e.r) ∘ e.f.map := funext (e.proj s b)
  rw [Space.component,image_image]
  change dimZ ((e.map s ∘ (s.S e.D e.K).proj b) '' connectedComponent x) = _
  rw [eq,
    ← @Subtype.range_val _ (connectedComponent x),← range_comp]
  exact lane_dimension s m n K (e.f.φ.af b * e.r) f e.emb

theorem special_iff_components (D : Datum) (K : D.Level) (Z : Set (s.S D K)) :
    s.Special D K Z ↔ ∃ e : FromSub D K, Comp (range (e.map s)) Z := by
  have spec := (s.house D K).spec
  have eq (e : FromSub D K) :
      Comp (range (e.map s)) Z ↔ ∃ z, Z = e.map s '' connectedComponent z := by
    refine comp_iff (e.map s) (fun z => spec.irr _ ⟨e,z,rfl⟩) (fun z => spec.closed _ ⟨e,z,rfl⟩) ?_ Z
    intro y z
    obtain ⟨⟨a,u⟩,rfl⟩ := (s.S e.D e.K).quotient.surjective y
    obtain ⟨⟨b,v⟩,rfl⟩ := (s.S e.D e.K).quotient.surjective z
    exact (dimension_at s e a u).trans
      ((same_dimension e.D u v).trans (dimension_at s e b v).symm)
  exact exists_congr fun e => (eq e).symm

theorem operators : Target ↔ SemiabelianTarget ∧ CorrespondenceTarget :=
  target_iff_operators (fun E x => Module.finrank ℂ (E.h x).night)
    same_dimension (@dimension_at) (fun t D K => (t.house D K).spec) special_iff_components

end JSP1045.Hecke
#print axioms JSP1045.Hecke.operators
#print axioms JSP1045.Hecke.special_iff_components
