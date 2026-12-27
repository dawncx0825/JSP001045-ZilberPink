import JSP1045.PrymNodeCenter
import JSP1045.PrymNodeProper
import JSP1045.PrymNodeLocal

/-! Proper étale geometry and a split model on the actual moving
family, without requiring its central anchor to be generic. -/
noncomputable section
namespace JSP1045.Prym.NodeOrbit.Family
open AlgebraicGeometry CategoryTheory Set Scheme IdealSheafData SFT
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open Central

variable {K V : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} (F : Family (K := K) M)

theorem split : Nonempty F.Split := by
  obtain ⟨W⟩ := F.m.transverse.linear
  obtain ⟨Y,p,y,_,h⟩ := Quad.representable (W.basisGen.pull F.Z.j.hom) (F.regular.pow 2)
  exact ⟨⟨Y,p,y,h⟩⟩

set_option maxHeartbeats 580000 in
theorem projective_nodes (dim : ∀ x, X.U.π.rdim x = 1) (D : F.Split) :
    Etale (nodes (X := F.Z.U) D F.regular).π ∧ IsProjective (nodes (X := F.Z.U) D F.regular).π := by
  have hd : ∀ x, F.Z.bar.π.rdim x = 1 := compact_dim F.Z fun x =>
    (Scheme.Hom.rdim_baseChange F.b.U.pb x).trans (dim _)
  obtain ⟨J,e⟩ := exists_ideal_line F.m.transverse.sr
  have et := F.m.transverse.zero_etale hd J e
  have two := two_raw (K := F.a.J) _ (node D F.regular ≫ F.Z.U.π)
  obtain ⟨f,sq⟩ := cart_zero F.m.transverse.sr F.Z.j.hom D two e
  have : IsOpenImmersion f := MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq.flip inferInstance
  have clo : IsClosed (range f) := by
    rw [range_cart_sq sq]
    have eq : J.subschemeι ⁻¹' range F.Z.j.hom =
        ⋂ i, (J.subschemeι ⁻¹' range (F.Z.D i).subschemeι)ᶜ := by
      ext x
      simp only [mem_preimage,mem_iInter,mem_compl_iff,range_subschemeι]
      exact F.Z.range _
    rw [eq]
    apply isClosed_iInter
    intro i
    exact (open_in_etale e et _ (MarkedSmoothing.etale_label F.Z hd i) (F.m.boundary_zero i)).isClosed_compl
  have : IsClosedImmersion f := IsClosedImmersion.iff_isPreimmersion.mpr ⟨inferInstance,clo⟩
  change Etale (node D F.regular ≫ F.Z.U.π) ∧ IsProjective (node D F.regular ≫ F.Z.U.π)
  rw [← F.Z.j.over,← Category.assoc,← sq.w,Category.assoc]
  have p : IsProjective (J.subschemeι ≫ F.Z.bar.π) := IsProjective.comp_isClosedImmersion _ _
  exact ⟨inferInstance,IsProjective.comp_isClosedImmersion _ _⟩


lemma glued_closed (Q : F.Split) : IsClosedImmersion (glue (X := F.Z.U) Q F.regular).hom := by
  have := (excision Q F.regular).closed
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion) (square Q F.regular) inferInstance

theorem pull_geometry (dim : ∀ x, X.U.π.rdim x = 1) (Q : F.Split)
    (e : Pass V F.a.J) {Y D : SchFT V.A} (r : Cart (Sp.map e.ψ) Y F.Z.U)
    (u : D ⟶ Y) (t : Cart (Sp.map e.ψ) D (nodes (X := F.Z.U) Q F.regular))
    (ht : t.Comm r u (glue Q F.regular)) :
    Etale D.π ∧ IsProjective D.π ∧ IsClosedImmersion u.hom ∧ D.X.IsSeparated := by
  obtain ⟨et,pr⟩ := F.projective_nodes dim Q
  have := F.glued_closed Q
  have p := IsProjective.of_isPullback t.pb pr
  exact ⟨MorphismProperty.of_isPullback (P := @Etale) t.pb et,p,
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) ht.pb inferInstance,
    ⟨by rw [← Limits.terminal.comp_from D.π];infer_instance⟩⟩

end JSP1045.Prym.NodeOrbit.Family
#print axioms JSP1045.Prym.NodeOrbit.Family.split
#print axioms JSP1045.Prym.NodeOrbit.Family.pull_geometry
