import JSP1045.PinkCoverModel

/-! Proper projection at any inclusion of levels and compact sets of representatives. -/
noncomputable section
namespace JSP1045.PinkBridge
open Set Topology OAI.AlgebraicGeometry.ZilberPink Pink
variable {D : Datum}

theorem forget_all_proper {J K : D.Level} (h : J.val ≤ K.val) :
    IsProperMap (forgetLevel h) := by
  obtain ⟨L,_,lk,lj,hs⟩ := shrink_normal K J
  have comp : forgetLevel h ∘ forgetLevel lj = forgetLevel lk := by
    funext z
    obtain ⟨⟨a,x⟩,rfl⟩ := (quotient D L).surjective z
    rfl
  refine isProperMap_of_comp_of_surj (forget_quotient lj).continuous
    (forget_quotient h).continuous ?_ (forget_quotient lj).surjective
  rw [comp]
  exact forget_proper lk hs

theorem compact_lift (J : D.Level) (a : D.P.af) (x : D.X)
    (C : Set (Double D J)) (hc : IsCompact C) :
    ∃ L : Set ↥(connectedComponent x), IsCompact L ∧
      ∀ u : ↥(connectedComponent x), sheet J a x u ∈ C →
        ∃ v ∈ L, sheet J a x v = sheet J a x u := by
  let m := PointedDomain.mk D x
  let π := sheet J a x
  choose B hB h using fun u : m.dom => m.compact_near u
  have op (u : m.dom) : IsOpen (π '' interior (B u)) :=
    sheet_open J a x _ isOpen_interior
  have cov : C ∩ range π ⊆ ⋃ u : m.dom, π '' interior (B u) := by
    rintro _ ⟨_,u,rfl⟩
    exact mem_iUnion.mpr ⟨u,u,mem_interior_iff_mem_nhds.mpr (h u),rfl⟩
  obtain ⟨T,ht⟩ := (hc.inter_right (sheet_closed J a x)).elim_finite_subcover _ op cov
  refine ⟨⋃ u ∈ T, B u,T.isCompact_biUnion fun u _ => hB u,?_⟩
  intro u hu
  obtain ⟨w,hw,v,hv,e⟩ := mem_iUnion₂.mp (ht (show π u ∈ C ∩ range π from
    ⟨hu,mem_range_self u⟩))
  exact ⟨v,mem_iUnion₂.mpr ⟨w,hw,interior_subset hv⟩,e⟩

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.forget_all_proper
#print axioms JSP1045.PinkBridge.compact_lift
