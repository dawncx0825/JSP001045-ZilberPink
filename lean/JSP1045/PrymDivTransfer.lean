import JSP1045.PrymDivEtale

/-! Pass a coordinate system containing the local equation of the
double cover to its quotient. -/
noncomputable section
set_option maxHeartbeats 65000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Limits Scheme
open OAI.NumberTheory.Transcendence

variable {X Y S : Scheme.{0}} {L : X.Line} {d : X.Raw} {p : Y ⟶ X}
    {y : Y.Raw} {z : Y} {f : X ⟶ S}

namespace Presentation

variable (c : Presentation d p y z)

lemma map (s : X.Raw) : c.i.rawMap (c.π.rawMap s) = c.j.rawMap (p.rawMap s) := by
  rw [← RingHom.comp_apply,← Hom.comp_rawMap,c.over,Hom.comp_rawMap,RingHom.comp_apply]

lemma transfer [LocallyOfFinitePresentation p] {ι : Type} (g : ι → Y.Raw) (u : ι → c.A.Raw)
    (hf : f.SmoothAt (p z))
    (he : ∀ j, c.i.rawMap (u j) = c.j.rawMap (g j))
    (hc : (c.π ≫ f).Coord (c.i c.v) (Sum.elim
      (fun _ : Unit => (c.w^2 - c.π.rawMap d) (c.i c.v)) (fun j => u j (c.i c.v)))) :
    (p ≫ f).Coord z (fun j => g j z) ∧ (p ≫ f).rdim z = f.rdim (p z) := by
  have := c.cut.closed
  have eq : c.i ≫ c.π ≫ f = c.j ≫ p ≫ f := by
    rw [← Category.assoc,c.over,Category.assoc]
  have h := hc.closed_sum c.fp c.ker
  have a : c.i.mapOs c.v ∘ (fun j => u j (c.i c.v)) =
      c.j.mapOs c.v ∘ (fun j => g j (c.j c.v)) :=
    funext fun j => congrFun (he j) c.v
  rw [eq,a] at h
  have C : (p ≫ f).Coord (c.j c.v) (fun j => g j (c.j c.v)) := h.of_open
  refine ⟨by rwa [c.center] at C,?_⟩
  have b := hc.restrict (e := Sum.inl) Sum.inl_injective
  have e := b.rdim_closed c.ker
  rw [← c.base] at hf
  rw [c.chart.smoothAt.rdim_comp hf,eq,(c.j.smoothAt c.v).rdim_comp C.smoothAt,
    c.chart.rdim_eq,Hom.rdim_of_etale c.j,c.base,c.center] at e
  omega

end Presentation

namespace Quad

variable {R : Type} [CommRing R] [IsLocalRing R]
abbrev oneCoord (w : R) : Unit → R := fun _ => w
abbrev pair (a b : R) := Sum.elim (oneCoord a) (oneCoord b)

lemma unital {a b : R} (ha : ¬ IsUnit a) (hb : ¬ IsUnit b) :
    Ideal.span (Set.range (pair a b)) ≠ ⊤ := by
  have h : Ideal.span (Set.range (pair a b)) ≤ IsLocalRing.maximalIdeal R := by
    rw [Ideal.span_le,Set.range_subset_iff]
    rintro (_ | _)
    · exact ha
    · exact hb
  exact ne_top_of_le_ne_top (Ideal.IsMaximal.ne_top (IsLocalRing.maximalIdeal.isMaximal R)) h

omit [IsLocalRing R] in
lemma rotate (a b : R) : Ideal.span (Set.range (pair (b^2-a) b)) =
    Ideal.span (Set.range (pair a b)) := by
  apply le_antisymm
  · let I := Ideal.span (Set.range (pair a b))
    have ha : a ∈ I := Ideal.subset_span ⟨Sum.inl (),rfl⟩
    have hb : b ∈ I := Ideal.subset_span ⟨Sum.inr (),rfl⟩
    rw [Ideal.span_le,Set.range_subset_iff]
    rintro (_ | _)
    · exact I.sub_mem (I.pow_mem_of_mem hb 2 (by decide)) ha
    · exact hb
  · let I := Ideal.span (Set.range (pair (b^2-a) b))
    have hf : b^2-a ∈ I := Ideal.subset_span ⟨Sum.inl (),rfl⟩
    have hb : b ∈ I := Ideal.subset_span ⟨Sum.inr (),rfl⟩
    rw [Ideal.span_le,Set.range_subset_iff]
    rintro (_ | _)
    · have e := I.sub_mem (I.pow_mem_of_mem hb 2 (by decide)) hf
      rw [sub_sub_cancel] at e
      exact e
    · exact hb

end Quad

open Quad in
lemma RootUniversal.ramified [IsLocallyNoetherian X] (h : RootUniversal L d p y)
    (hd : (L^2).Reg d) (hu : ¬ IsUnit (d (p z)))
    (hf : f.Coord (p z) (fun _ : Unit => d (p z))) :
    (p ≫ f).Coord z (fun _ : Unit => y z) ∧ (p ≫ f).rdim z = f.rdim (p z) := by
  have := (h.finite_flat hd).1
  obtain ⟨c⟩ := h.presentation hd z
  refine c.transfer (fun _ : Unit => y) (fun _ => c.w) hf.smoothAt (fun _ => c.root) ?_
  have hw := mt (c.unit_iff.trans (h.toRoot.unit_iff z)).mp hu
  rw [← c.base] at hf hu
  have ha := mt (c.π.isUnit_rawMap d (c.i c.v)).mp hu
  have hb := c.chart.coord.comp hf
  exact hb.of_same_span (unital ha hw) (rotate _ _) (le_refl _)

end JSP1045.Prym
#print axioms JSP1045.Prym.RootUniversal.ramified
