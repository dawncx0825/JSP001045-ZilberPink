import JSP1045.PrymDivLocal
import JSP1045.PrymDivFlat

/-! Étaleness outside the branch divisor, in residue characteristic
different from two. -/
noncomputable section
set_option maxHeartbeats 65000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Limits Scheme
open OAI.NumberTheory.Transcendence

variable {X Y : Scheme.{0}} {L : X.Line} {d : X.Raw} {p : Y ⟶ X} {y : Y.Raw} {z : Y}

lemma Root.unit_iff (h : Root L d p y) (z : Y) :
    IsUnit (y z) ↔ IsUnit (d (p z)) := by
  rw [← p.isUnit_rawMap,← h.sq,Pi.pow_apply,isUnit_pow_iff (by decide : 2 ≠ 0)]

namespace Presentation
variable (c : Presentation d p y z)

lemma base : c.π (c.i c.v) = p z := by
  rw [← Hom.comp_apply,c.over,Hom.comp_apply,c.center]

lemma unit_iff : IsUnit (c.w (c.i c.v)) ↔ IsUnit (y z) := by
  rw [← c.i.isUnit_rawMap,c.root,c.j.isUnit_rawMap,c.center]

lemma fp [LocallyOfFinitePresentation p] : c.i.FPAt c.v :=
  Hom.FPAt.of_comp (by rw [c.over];exact Hom.fpAt _ _) c.chart.fpAt

lemma ker : c.i.ker.stalk (c.i c.v) =
    Ideal.span (Set.range (fun _ : Unit => (c.w^2 - c.π.rawMap d) (c.i c.v))) := by
  rw [c.cut.stalk,Set.range_const]

include c in
lemma etale [LocallyOfFinitePresentation p] (hu : IsUnit (y z))
    (h2 : IsUnit (2 : X.Os (p z))) : p.EtaleAt z := by
  have := c.cut.closed
  have two : IsUnit (2 : c.A.Os (c.i c.v)) := by
    rw [← c.base] at h2
    simpa only [map_ofNat] using h2.map (c.π.mapOs (c.i c.v))
  have a := Quad.square_coord c.chart.coord (c.unit_iff.mpr hu) two (d (c.π (c.i c.v)))
  have b := a.closed c.fp c.ker
  have e := a.rdim_closed c.ker
  rw [c.chart.rdim_eq] at e
  have k := b.etaleAt (by omega)
  rw [c.over] at k
  simpa only [c.center] using k.of_open

end Presentation

lemma RootUniversal.etale [IsLocallyNoetherian X] (h : RootUniversal L d p y)
    (hd : (L^2).Reg d) (hu : IsUnit (d (p z))) (h2 : IsUnit (2 : X.Os (p z))) :
    p.EtaleAt z := by
  have := (h.finite_flat hd).1
  obtain ⟨c⟩ := h.presentation hd z
  exact c.etale ((h.toRoot.unit_iff z).mpr hu) h2

end JSP1045.Prym
#print axioms JSP1045.Prym.RootUniversal.etale
