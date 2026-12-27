import JSP1045.PrymNodeCart
import JSP1045.PrymCentralFiber
import OAI.NumberTheory.Transcendence.Geo.PD.PairPull

/-! Boundary labels are open and closed inside the relative simple
zero divisor. Removing them leaves a smooth projective node scheme. -/
noncomputable section
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Function SFT Set Scheme IdealSheafData
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open Central

lemma open_in_etale {T X Z : Scheme.{0}} {π : X ⟶ T} {s : X.Raw}
    {I : X.IdealSheafData} (e : ∀ x, I.stalk x = Ideal.span {s x})
    (hi : Etale (I.subschemeι ≫ π)) (j : Z ⟶ X) (he : Etale (j ≫ π))
    (hz : j.rawMap s = 0) : IsOpen (I.subschemeι ⁻¹' range j) := by
  obtain ⟨f,hf⟩ := lift_zero e _ hz
  have : Etale (f ≫ I.subschemeι ≫ π) := by rw [← Category.assoc,hf]; exact he
  have := Etale.of_comp f (I.subschemeι ≫ π)
  rw [← hf]
  change IsOpen (I.subschemeι ⁻¹' range (I.subschemeι ∘ f))
  rw [Set.range_comp, Set.preimage_image_eq _ I.subschemeι.isClosedEmbedding.injective]
  exact f.isOpenMap.isOpen_range

namespace MarkedSmoothing
variable {K : Hall} {X : SNC K.A} {I : Type}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ} (F : MarkedSmoothing X z N)

lemma etale_label {B : Hall} (Q : SNC B.A) (hd : ∀ x, Q.bar.π.rdim x = 1) (i : Q.Label) :
    Etale ((Q.D i).subschemeι ≫ Q.bar.π) := by
  have sm := (Q.snc.stratum_one i (Q.D i).ker_subschemeι).smooth
  apply Scheme.Hom.etale_iff_forall_etaleAt.mpr
  intro x
  apply (Scheme.Hom.smoothAt _ x).etaleAt
  have he := (Q.snc.sncAt ((Q.D i).subschemeι x)).rdim_stratum_range (i := (Q.D i).subschemeι)
    (e := fun _ : Unit => i) (injective_of_subsingleton _) (by simp)
  simpa [hd] using he.symm

set_option maxHeartbeats 580000 in
theorem projective_nodes (dim : ∀ x, X.U.π.rdim x = 1) (D : F.Split) :
    Etale (nodes (X := F.Z.U) D F.reg).π ∧ IsProjective (nodes (X := F.Z.U) D F.reg).π := by
  have hd : ∀ x, F.Z.bar.π.rdim x = 1 := compact_dim F.Z fun x =>
    (Scheme.Hom.rdim_baseChange F.a.U.pb x).trans (dim _)
  obtain ⟨J,e⟩ := exists_ideal_line F.m.transverse.sr
  have et := F.m.transverse.zero_etale hd J e
  have two := two_raw (K := F.B) _ (node D F.reg ≫ F.Z.U.π)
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
    exact (open_in_etale e et _ (etale_label F.Z hd i) (F.m.boundary_zero i)).isClosed_compl
  have : IsClosedImmersion f := IsClosedImmersion.iff_isPreimmersion.mpr ⟨inferInstance,clo⟩
  change Etale (node D F.reg ≫ F.Z.U.π) ∧ IsProjective (node D F.reg ≫ F.Z.U.π)
  rw [← F.Z.j.over,← Category.assoc,← sq.w,Category.assoc]
  have p : IsProjective (J.subschemeι ≫ F.Z.bar.π) := IsProjective.comp_isClosedImmersion _ _
  exact ⟨inferInstance,IsProjective.comp_isClosedImmersion _ _⟩

end MarkedSmoothing
end JSP1045.Prym
#print axioms JSP1045.Prym.MarkedSmoothing.projective_nodes
