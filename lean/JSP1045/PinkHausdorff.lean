/-
SPDX-License-Identifier: Apache-2.0
The closed sheet argument adapts Space.component from OpenAI/math and
contributors, 25d68c071b4859f800ddbe07a3d51f37830104d2,
OAI/AlgebraicGeometry/ZilberPink/Pink/Projection.lean.
-/
import JSP1045.PinkCharts
import JSP1045.PinkSheet

/-! Hausdorff separation for the topological double quotient at arbitrary level. -/
noncomputable section
namespace JSP1045.PinkBridge
open Set Topology Filter OAI.AlgebraicGeometry.ZilberPink Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups
variable {D : Datum}

theorem sheet_closed (K : D.Level) (a : D.P.af) (x : D.X) :
    IsClosed (range (sheet K a x)) := by
  have eq : range (sheet K a x) = proj D K a '' connectedComponent x := by
    change range (proj D K a ∘ (Subtype.val : ↥(connectedComponent x) → D.X)) = _
    rw [range_comp, Subtype.range_val]
  rw [eq]
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro y hy
  obtain ⟨⟨b,z⟩,rfl⟩ := (quotient D K).surjective y
  refine ⟨_,?_,open_double K b _ (D.component_open z),z,mem_connectedComponent,rfl⟩
  rintro _ ⟨w,hw,rfl⟩ ⟨u,hu,e⟩
  obtain ⟨g,rfl,t⟩ := (proj_eq K w u b a).mp e.symm
  exact hy ⟨_,by
    rw [connectedComponent_eq hu]
    exact (Datum.continuous_smul _).mapsTo_connectedComponent w
      (by rw [← connectedComponent_eq hw]; exact mem_connectedComponent),
    ((proj_eq K ..).mpr ⟨g,rfl,t⟩).symm⟩

private theorem separate_sheet (K : D.Level) (a : D.P.af) (x : D.X)
    (u v : ↥(connectedComponent x)) (ne : sheet K a x u ≠ sheet K a x v) :
    Disjoint (𝓝 (sheet K a x u)) (𝓝 (sheet K a x v)) := by
  let m := PointedDomain.mk D x
  let L : m.Level := ⟨_,K.property.conj a⁻¹⟩
  have := m.t2
  have := m.locCompact
  obtain ⟨A,ca,ha⟩ := m.compact_near u
  obtain ⟨B,cb,hb⟩ := m.compact_near v
  let C := A ∪ B
  have c : IsCompact C := ca.union cb
  let S := {t : m.dom → m.dom | ∃ g ∈ m.Gamma L, t = m.act g ∧ ∃ z ∈ C, t z ∈ C}
  have fs : S.Finite := finite_transport m L (arith_transport_center m L c c)
  have ev : ∀ᶠ z in 𝓝 ((u : m.dom),(v : m.dom)), ∀ t ∈ S, t z.1 ≠ z.2 := by
    apply (eventually_all_finite fs).mpr
    rintro _ ⟨g,hg,rfl,_⟩
    apply (((m.cont_act g).comp continuous_fst).continuousAt.ne_iff_eventually_ne
      continuous_snd.continuousAt).mp
    intro e
    obtain ⟨gm,gr,hd⟩ := (mem_Gamma _).mp hg
    apply ne
    refine (proj_eq K u.val v.val a a).mpr ⟨⟨g,gr⟩,(act_val gm u).symm.trans
      (congrArg (Subtype.val : m.dom → D.X) e),?_⟩
    change a⁻¹ * D.P.diag ⟨g,gr⟩ * a⁻¹⁻¹ ∈ K.val at hd
    rwa [inv_inv] at hd
  obtain ⟨U,V,ou,hu,ov,hv,sub⟩ := mem_nhds_prod_iff'.mp (inter_mem (prod_mem_nhds ha hb) ev)
  refine Filter.disjoint_iff.mpr ⟨_,((sheet_open K a x) U ou).mem_nhds
    (mem_image_of_mem _ hu),_,((sheet_open K a x) V ov).mem_nhds (mem_image_of_mem _ hv),?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨s,hs,rfl⟩ ⟨t,ht,e⟩
  obtain ⟨⟨hA,hB⟩,p⟩ := sub (mk_mem_prod hs ht)
  obtain ⟨g,k,hg⟩ := (proj_eq K s.val t.val a a).mp e.symm
  have gm : g.val ∈ m.moves := (m.moves_iff (D.rationalLift g) s).mpr (k.symm ▸ t.property)
  have hL : g.val ∈ m.Gamma L := by
    refine (mem_Gamma _).mpr ⟨gm,g.property,?_⟩
    change a⁻¹ * D.P.diag g * a⁻¹⁻¹ ∈ K.val
    rwa [inv_inv]
  have et : m.act g.val s = t := Subtype.ext ((act_val gm s).trans k)
  exact p _ ⟨g.val,hL,rfl,s,Or.inl hA,et.symm ▸ Or.inr hB⟩ et

theorem double_t2 (K : D.Level) : T2Space (Double D K) := by
  rw [t2Space_iff_disjoint_nhds]
  intro y z ne
  obtain ⟨⟨a,x⟩,rfl⟩ := (quotient D K).surjective y
  let u : ↥(connectedComponent x) := ⟨x,mem_connectedComponent⟩
  by_cases hz : z ∈ range (sheet K a x)
  · obtain ⟨v,rfl⟩ := hz
    exact separate_sheet K a x u v ne
  · exact Filter.disjoint_iff.mpr ⟨_,(sheet_open K a x).isOpen_range.mem_nhds
      (mem_range_self u),_,(sheet_closed K a x).isOpen_compl.mem_nhds hz,
      disjoint_compl_right⟩

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.double_t2
