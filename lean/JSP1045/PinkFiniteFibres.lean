import JSP1045.PinkNormalOrbit
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

noncomputable section
namespace JSP1045.PinkBridge
open Set Topology _root_.AlgebraicGeometry
open OAI.AlgebraicGeometry.ZilberPink AG
open OAI.NumberTheory.Transcendence
variable {X Y : Type} [Var X] [Var Y] {q : X → Y}

theorem finite_arrow (hq : ProperMorph q) (fin : ∀ y, (q ⁻¹' {y}).Finite) :
    IsFinite hq.morph.arrow.hom := by
  let f := hq.morph.arrow.hom
  have : IsProper f := hq.prop
  suffices LocallyQuasiFinite f from IsFinite.of_isProper_of_locallyQuasiFinite f
  rw [← Scheme.Hom.quasiFiniteLocus_eq_top_iff]
  apply top_le_iff.mp
  intro x _
  by_contra h
  obtain ⟨a,ha⟩ := nonempty_preimage_supp
    (constr_closed f.quasiFiniteLocus.isOpen.isClosed_compl) ⟨x,h⟩
  apply ha
  change f.QuasiFiniteAt (supp a)
  have e : (f ⁻¹' {supp (q a)}) ⊆ supp '' (q ⁻¹' {q a}) := by
    have cl : IsClosed (supp '' (q ⁻¹' {q a})) := by
      rw [← biUnion_of_singleton (q ⁻¹' {q a})]
      rw [image_iUnion₂]
      exact (fin _).isClosed_biUnion fun z _ => by rw [image_singleton]; exact isClosed_supp_singleton z
    apply (preimage_supp_subset_iff (constr_closed ((isClosed_supp_singleton _).preimage f.continuous))
      (constr_closed cl)).mp
    intro b hb
    exact ⟨b,supp_injective ((hq.morph.hom_supp b).symm.trans hb),rfl⟩
  have hfin : (f ⁻¹' {f (supp a)}).Finite := by
    rw [show f (supp a) = _ from hq.morph.hom_supp a]
    exact ((fin _).image supp).subset e
  have : Finite (f.fiber (f (supp a))) := (f.fiberHomeo _).finite_iff.mpr hfin
  exact Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr (isOpen_discrete _)

theorem fibre_supp (hq : Morph q) (hf : IsFinite hq.arrow.hom) (y : Y)
    (x : (model X).X) (h : hq.arrow.hom x = supp y) : ∃ z : X, supp z = x := by
  rw [← mem_range,range_supp]
  let s := hq.arrow.hom ⁻¹' {supp y}
  have cl : IsClosed s := (isClosed_supp_singleton y).preimage hq.arrow.hom.continuous
  have : DiscreteTopology s := isDiscrete_iff_discreteTopology.mp (hq.arrow.hom.isDiscrete_preimage_singleton (supp y))
  have a := cl.isClosedMap_subtype_val ({⟨x,h⟩} : Set s) (isClosed_discrete _)
  rw [image_singleton] at a
  exact a

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.finite_arrow
#print axioms JSP1045.PinkBridge.fibre_supp
