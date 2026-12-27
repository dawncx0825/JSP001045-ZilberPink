import JSP1045.PinkPolarSplitting
import JSP1045.PinkPureCharts

/-! Realize the simple factors of the adjoint group by pointed prime
domains, keeping both the tangent test and compact reduction. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink PointedDomain Hodge
open OAI.NumberTheory.Transcendence Groups QGrp Set
attribute [local instance 100] LieRing.ofAssociativeRing
variable {G : QGrp} {m : PointedDomain} {a : m.P.Hom G}

lemma SimpleTest.arrow (s : SimpleTest G) (red : m.P.Red) (ha : a.Adjoint) :
    ∃ b : PrimeArrow m,
      (∀ x : m.P.lie, b.f.φ.d x = 0 → s.f.d (a.d x) = 0) ∧
      ∀ (Y : Type) (v : Y → m.P), IntegralRange (b.f.φ ∘ v) →
        IntegralRange (s.f ∘ a ∘ v) := by
  let p := s.f.comp a
  have hp : Function.Surjective p := s.onto.comp ha.1
  have seed : ((m.h m.pt).map p).PureSeed :=
    ((m.D.varnish m.pt.val).push p (fun _ => rfl) hp).pureSeed
      ((m.D.frost m.pt.val).push m.D.conn p (fun _ => rfl) hp)
      ((ha.crest m.D.conn red).quotient s.f s.onto) s.minimal s.nontriv
  obtain ⟨n,f,hn,b,e⟩ := seed.prime
  have hue (t) : (f.comp p) (m.h m.pt t) = n.h n.pt t := by rw [e]; rfl
  obtain ⟨q,hq,_⟩ := PointedDomain.Hom.of_injective (f.comp p) m.pt n.pt hue hn.inj
  obtain ⟨j,u,-⟩ := f.inverse b
  refine ⟨⟨n,hn,q⟩,fun x hx => ?_,fun Y v h => ?_⟩
  · change q.φ.d x = 0 at hx
    rw [hq,QGrp.Hom.d_comp] at hx
    unfold p at hx
    rw [QGrp.Hom.d_comp] at hx
    exact f.inj_d b.1 (hx.trans (map_zero _).symm)
  · change IntegralRange (q.φ ∘ v) at h
    rw [hq] at h
    obtain ⟨C,c,r⟩ := SimpleTest.into h j
    refine ⟨C,c,fun y => ?_⟩
    obtain ⟨g,hg,ey⟩ := r y
    change j (g * f (s.f (a (v y)))) ∈ C at ey
    rw [map_mul,u] at ey
    exact ⟨_,hg,ey⟩

theorem compact_prime_tests (red : m.P.Red) (ha : a.Adjoint) :
    ∃ (I : Type) (_ : Fintype I) (b : I → PrimeArrow m), SeparatesRays b ∧
    ∀ (Y : Type) (v : Y → m.P), (∀ i, IntegralRange ((b i).f.φ ∘ v)) → IntegralRange (a ∘ v) := by
  obtain ⟨I,fi,s,ker,compact⟩ := SimpleTest.tests (ha.crest m.D.conn red)
  choose b det k using fun i => (s i).arrow red ha
  refine ⟨I,fi,b,⟨fun x X h => Subtype.ext ?_⟩,
    fun Y v hv => compact Y (a ∘ v) (fun i => k i Y v (hv i))⟩
  have d : a.d X.val = 0 := ker _ (fun i => det i _ (congrArg Subtype.val (h i)))
  apply Submodule.disjoint_def.mp (m.h x).horizon.disjoint _ X.property
  apply (m.h x).still_day
  apply (m.h x).adj_mem_piece.mpr
  intro t
  rw [(ha.d_eq_zero _).mp d]
  simp [char]

theorem proper_charts (red : m.P.Red) (ha : a.Adjoint) :
    ∃ (I : Type) (_ : Fintype I) (r : I → PrimeForms m),
      SeparatesRays (fun i => (r i).a) ∧
      ∀ (Y : Type) (v : Y → m.P), (∀ i, IntegralRange ((r i).a.f.φ ∘ v)) → IntegralRange (a ∘ v) := by
  obtain ⟨I,fi,b,sep,test⟩ := compact_prime_tests red ha
  choose L hl using fun i => (b i).target.exists_crisp (b i).prime.centerless
  choose r er _sub using fun i => PrimeForms.exists_of_prime (b i) (L i) (hl i)
  refine ⟨I,fi,r,?_,fun Y v h => test Y v ?_⟩
  · exact (funext er : (fun i => (r i).a) = b).symm ▸ sep
  · intro i
    rw [← er i]
    exact h i

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.proper_charts
