import JSP1045.PrymDivTransfer
import OAI.NumberTheory.Transcendence.Geo.Smooth.Morse
import OAI.NumberTheory.Transcendence.Geo.Smooth.Perturb

/-! Conversely, smoothness of the double cover forces a simple branch
divisor. This implication uses the nonzero equation in a smooth ambient
chart, obtained by differentiating in the square-root direction. -/
noncomputable section
set_option maxHeartbeats 90000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Limits Scheme Set
open OAI.NumberTheory.Transcendence

variable {X Y S : Scheme.{0}} {L : X.Line} {d : X.Raw} {p : Y ⟶ X}
    {y : Y.Raw} {z : Y} {f : X ⟶ S}

namespace Presentation
variable (c : Presentation d p y z)

lemma eq_nonzero (h2 : IsUnit (2 : c.A.Os (c.i c.v))) :
    (c.w^2 - c.π.rawMap d) (c.i c.v) ≠ 0 := by
  let a := c.i c.v
  let t := fun _ : Unit => c.w
  have hw : c.π.derivRaw t () c.w a = 1 :=
    (c.chart.derivRaw_coord t () ()).trans (ite_eq_left rfl)
  intro h
  have e : c.π.derivRaw t () (c.w^2 - c.π.rawMap d) a = 0 := by
    rw [c.π.derivRaw_congr t () (h := (0 : c.A.Raw)) h,map_zero,Pi.zero_apply]
  rw [sq,map_sub,Hom.derivRaw_mul,Hom.derivRaw_base,sub_zero,
    Pi.add_apply,Pi.mul_apply,hw,mul_one,← two_mul] at e
  have ha : c.w a = 0 := h2.mul_left_cancel (e.trans (mul_zero _).symm)
  have hb : c.π.derivRaw t () c.w a = 0 := by
    rw [c.π.derivRaw_congr t () (h := (0 : c.A.Raw)) ha,map_zero,Pi.zero_apply]
  exact one_ne_zero (hw.symm.trans hb)

lemma coord_eq (h2 : IsUnit (2 : c.A.Os (c.i c.v))) (hf : f.SmoothAt (p z))
    (hp : (p ≫ f).SmoothAt z) :
    (c.π ≫ f).Coord (c.i c.v) (fun _ : Unit => (c.w^2 - c.π.rawMap d) (c.i c.v)) := by
  have := c.cut.closed
  have hh : (c.i ≫ c.π ≫ f).SmoothAt c.v := by
    rw [← Category.assoc,c.over,Category.assoc]
    exact (c.j.smoothAt _).comp (by rw [c.center];exact hp)
  rw [← c.base] at hf
  have ha := c.chart.smoothAt.comp hf
  refine Hom.coord_of_closed hh ha c.ker ?_
  obtain ⟨t,_,ht⟩ := hh.exists_coord_closed ha
  by_contra! hn
  have : IsEmpty (Fin ((c.π ≫ f).rdim (c.i c.v) - (c.i ≫ c.π ≫ f).rdim c.v)) := by
    simp at hn
    exact ⟨fun i => by have := i.isLt; omega⟩
  rw [range_eq_empty,Ideal.span_empty] at ht
  have hm : (c.w^2 - c.π.rawMap d) (c.i c.v) ∈ c.i.ker.stalk (c.i c.v) := by
    rw [c.cut.stalk]
    exact Ideal.subset_span rfl
  rw [ht] at hm
  exact c.eq_nonzero h2 hm

lemma coord_base (h2 : IsUnit (2 : c.A.Os (c.i c.v))) (hf : f.SmoothAt (p z))
    (hp : (p ≫ f).SmoothAt z) (hw : ¬ IsUnit (c.w (c.i c.v))) :
    f.Coord (p z) (fun _ : Unit => d (p z)) := by
  have hc := c.coord_eq h2 hf hp
  rw [← c.base] at hf ⊢
  apply Hom.Coord.of_precomp _ hf
  let x := c.A.ptRes (c.i c.v)
  have ex : x.support = c.i c.v := pt.support_ptRes _
  have ew : x.eval c.w = 0 := by
    dsimp only [x]
    rw [pt.eval_ptRes,res_eq_zero_iff]
    exact hw
  rw [← ex] at hc ⊢
  apply (hc.smoothAt.coord_unit_iff x (c.π.rawMap d)).mpr
  intro h
  apply hc.not_critical (fun _ : Unit => c.w^2 - c.π.rawMap d) ()
  intro v
  rw [Hom.Tangent.raw_sub,sq,Hom.Tangent.raw_mul,ew,h v,zero_mul,zero_add,sub_zero]

end Presentation

lemma RootUniversal.simple_branch [IsLocallyNoetherian X] (H : RootUniversal L d p y)
    (hd : (L^2).Reg d) (hf : f.SmoothAt (p z)) (hp : (p ≫ f).SmoothAt z)
    (h2 : IsUnit (2 : X.Os (p z))) (hu : ¬ IsUnit (d (p z))) :
    f.Coord (p z) (fun _ : Unit => d (p z)) := by
  obtain ⟨c⟩ := H.presentation hd z
  have hw := mt (c.unit_iff.trans (H.toRoot.unit_iff z)).mp hu
  rw [← c.base] at h2
  have two : IsUnit (2 : c.A.Os (c.i c.v)) := by
    simpa only [map_ofNat] using h2.map (c.π.mapOs (c.i c.v))
  exact c.coord_base two hf hp hw

end JSP1045.Prym
#print axioms JSP1045.Prym.RootUniversal.simple_branch
