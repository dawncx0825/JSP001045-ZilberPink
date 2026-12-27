/-
SPDX-License-Identifier: Apache-2.0
The étale criterion follows the stratum dimension formula in OpenAI/math,
OpenAI and contributors, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
lean/OAI/NumberTheory/Transcendence/Geo/Smooth/Closed.lean.
-/
import JSP1045.PrymLinear
import OAI.NumberTheory.Transcendence.Geo.An.Etale

/-! Every subspace of the relative simple zero locus has discrete
complex fibers. This applies also to the intersection of the two sheets. -/
noncomputable section
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Function Scheme IdealSheafData
open OAI.NumberTheory.Transcendence

variable {T X Y : Scheme.{0}} {π : X ⟶ T} {L : X.Line} {s h : X.Raw}

lemma Transverse.zero_etale [Smooth π] (b : Transverse π L s h)
    (hd : ∀ x, π.rdim x = 1) (I : X.IdealSheafData)
    (e : ∀ x, I.stalk x = Ideal.span {s x}) : Etale (I.subschemeι ≫ π) := by
  have sn : π.SNC (fun _ : Unit => I) := by
    refine ⟨inferInstance,inferInstance,fun _ => fg_line b.sr e,fun x => ?_⟩
    by_cases hx : IsUnit (s x)
    · have : IsEmpty {i : Unit // x ∈ I.support} := by
        rw [mem_support_iff_stalk_ne_top,e,Ne,Ideal.span_singleton_eq_top]
        exact ⟨fun i => i.2 hx⟩
      exact ⟨isEmptyElim,Scheme.Hom.coord_empty.mpr (π.smoothAt x),isEmptyElim⟩
    exact ⟨fun _ => s x,(b.simple x hx).2.restrict (e := Subtype.val) Subtype.val_injective,
      fun _ => e x⟩
  have sm := (sn.stratum_one () I.ker_subschemeι).smooth
  apply Scheme.Hom.etale_iff_forall_etaleAt.mpr
  intro x
  apply (Scheme.Hom.smoothAt _ x).etaleAt
  have he := (sn.sncAt (I.subschemeι x)).rdim_stratum_range (i := I.subschemeι)
    (e := fun _ : Unit => ()) (injective_of_subsingleton _) (by simp)
  simpa [hd] using he.symm

lemma discrete_subfiber {Z : Scheme.{0}} (p : Z ⟶ T) [Etale p]
    (f : Y ⟶ Z) [Mono f] (t : T.pt ℂ) : DiscreteTopology ((f ≫ p).fiberPt t) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  obtain ⟨U,ho,hu,hi⟩ := p.isLocalHomeomorph_pt.isLocallyInjective (f.pt x.val)
  let g : (f ≫ p).fiberPt t → Z.pt ℂ := fun y => f.pt y.val
  have hg : Continuous g := f.continuous_pt.comp continuous_subtype_val
  suffices g ⁻¹' U = {x} by rw [← this]; exact ho.preimage hg
  ext y
  refine ⟨fun hy => Subtype.ext (f.pt_injective (hi hy hu ?_)),by rintro rfl; exact hu⟩
  rw [← Scheme.pt.pt_comp,← Scheme.pt.pt_comp,y.property,x.property]

theorem Transverse.discrete [Smooth π] (b : Transverse π L s h)
    (hd : ∀ x, π.rdim x = 1) (a : Y ⟶ X) [Mono a] (eq : a.rawMap s = 0)
    (t : T.pt ℂ) : DiscreteTopology ((a ≫ π).fiberPt t) := by
  obtain ⟨I,e⟩ := exists_ideal_line b.sr
  have := b.zero_etale hd I e
  have le : I.subschemeι.ker ≤ a.ker := by
    rw [I.ker_subschemeι,a.le_ker_iff_stalk]
    intro y
    rw [e,Ideal.span_singleton_le_iff_mem]
    exact congrFun eq y
  let f := IsClosedImmersion.lift I.subschemeι a le
  have hf : f ≫ I.subschemeι = a := IsClosedImmersion.lift_fac .. 
  have : Mono (f ≫ I.subschemeι) := hf.symm ▸ inferInstanceAs (Mono a)
  have : Mono f := mono_of_mono f I.subschemeι
  rw [← hf,Category.assoc]
  exact discrete_subfiber _ _ _

end JSP1045.Prym
#print axioms JSP1045.Prym.Transverse.discrete
