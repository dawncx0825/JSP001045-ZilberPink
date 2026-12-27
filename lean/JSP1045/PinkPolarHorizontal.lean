import JSP1045.PinkPolarProject
import Mathlib.Topology.Homotopy.Lifting

/-! Horizontal slices are finite coverings of the reductive domain. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups Matrix QGrp Hodge Analytic
open Filter Set Topology
open scoped RealApproximation Matrix.Norms.Operator PointedDomain

namespace PolarOrigin
variable {m n : PointedDomain} (O : PolarOrigin m) {q : m.Hom n}

def horizontal (q : m.Hom n) (x : m.dom) : O.slice x → n.dom :=
  q.onDom ∘ Subtype.val

theorem open_horizontal (hq : q.φ.RQ) (x : m.dom) : IsOpenMap (O.horizontal q x) := by
  intro U hu
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨s,hs,c,a⟩ := q.local_section hq.1 y.val
  have t := ((O.continuous_project x).continuousAt.comp c.continuousAt).tendsto
  rw [Function.comp_apply,hs,O.project_self] at t
  filter_upwards [t.eventually (hu.mem_nhds hy),a] with z hz e
  exact ⟨_,hz,(O.project_pure hq x (s z)).trans e⟩

lemma horizontal_eq (hq : q.φ.RQ) {x : m.dom} (u v : O.slice x)
    (he : O.horizontal q x u = O.horizontal q x v) : m.h u = m.h v := by
  obtain ⟨p⟩ := plate_exists m.P.rind_drop.normal m.D.drop.normal m.D.drop.le
  have t : O.T u = O.T v := Eq.trans u.property (Eq.symm v.property)
  apply O.separates p hq
  · exact Hodge.ext_fun fun s => ((q.hue _ s).symm.trans
      ((congrArg (fun y => n.h y s) he).trans (q.hue _ s)))
  · rw [middle,t_eq t]; rfl
  · rw [center,t_eq t]; rfl
  where
    t_eq {u v} (e : O.T u = O.T v) : O.t u = O.t v := by rw [PolarOrigin.t,e]

theorem local_horizontal (hq : q.φ.RQ) (x : m.dom) :
    IsLocalHomeomorph (O.horizontal q x) := by
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro y
  have c : Continuous (fun z : O.slice x => z.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  have ev : ∀ᶠ z : O.slice x × O.slice x in 𝓝 (y,y),
      O.horizontal q x z.1 = O.horizontal q x z.2 → z.1 = z.2 := by
    have h := ((c.comp continuous_fst).prodMk (c.comp continuous_snd)).tendsto (y,y)
    filter_upwards [h.eventually (m.D.local_inj y.val.val)] with z hz e
    exact Subtype.ext (Subtype.ext (hz (O.horizontal_eq hq _ _ e)))
  obtain ⟨U,ho,hu,h⟩ := exists_nhds_square ev
  refine ⟨U,ho.mem_nhds hu,.of_continuous_injective_isOpenMap
    ((q.cont.comp continuous_subtype_val).comp continuous_subtype_val) ?_
    ((O.open_horizontal hq x).comp ho.isOpenMap_subtype_val)⟩
  exact fun a b e => Subtype.ext (h (show (a.val,b.val) ∈ U ×ˢ U from ⟨a.property,b.property⟩) e)

theorem proper_horizontal (hq : q.φ.RQ) (x : m.dom) : IsProperMap (O.horizontal q x) := by
  have := n.locCompact
  have := n.t2
  have := m.t2
  have c := (O.local_horizontal hq x).continuous
  refine isProperMap_iff_isCompact_preimage.mpr ⟨c,?_⟩
  intro S hs
  obtain ⟨p⟩ := plate_exists m.P.rind_drop.normal m.D.drop.normal m.D.drop.le
  obtain ⟨L,hL,a⟩ := O.coordinates_compact p hq hs
    (isCompact_singleton (x := O.middle p x)) (isCompact_singleton (x := O.center x))
  have closed : IsClosed (O.slice x) := isClosed_eq O.continuous_T continuous_const
  apply (closed.isClosedEmbedding_subtypeVal.isCompact_preimage hL).of_isClosed_subset
    (hs.isClosed.preimage c)
  intro z hz
  have e : O.T z = O.T x := z.property
  apply a _ hz
  · rw [mem_singleton_iff,middle,PolarOrigin.t,e]; rfl
  · rw [mem_singleton_iff,center,PolarOrigin.t,e]; rfl

theorem cover_horizontal (hq : q.φ.RQ) (x : m.dom) : IsCoveringMap (O.horizontal q x) := by
  have := m.t2
  have p := O.proper_horizontal hq x
  have l := O.local_horizontal hq x
  exact fun y => p.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    (fun _ _ => (p.isCompact_preimage isCompact_singleton).finite
      (.of_openPartialHomeomorph _ Set.Subset.rfl (fun z _ => by obtain ⟨φ,h,e⟩ := l z; exact ⟨φ,h,e.symm⟩)))
    l.isLocalHomeomorphOn y (Set.mem_univ y)

theorem lift_horizontal (hq : q.φ.RQ) (x : m.dom) {Z : Type}
    [TopologicalSpace Z] [SimplyConnectedSpace Z] [LocallyPathConnectedSpace Z]
    {a : Z → n.dom} (ha : Continuous a) (z : Z) (e : q.onDom x = a z) :
    ∃ b : Z → m.dom, Continuous b ∧ b z = x ∧ q.onDom ∘ b = a ∧ ∀ u, O.T (b u) = O.T x := by
  obtain ⟨b,⟨h,g⟩,-⟩ := (O.cover_horizontal hq x).existsUnique_continuousMap_lifts
    ⟨a,ha⟩ z ⟨x,rfl⟩ e
  exact ⟨Subtype.val ∘ b,continuous_subtype_val.comp b.continuous,congrArg Subtype.val h,g,
    fun u => (b u).property⟩

end PolarOrigin
#print axioms PolarOrigin.lift_horizontal
end JSP1045.PinkBridge
