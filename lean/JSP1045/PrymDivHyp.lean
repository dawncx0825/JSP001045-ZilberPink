import JSP1045.PrymDivFrame
import OAI.NumberTheory.Transcendence.Geo.Ideal.Hypersurface
import OAI.NumberTheory.Transcendence.Geo.Smooth.Closed

/-! The standard affine line presentation and its Jacobian away from the
branch locus. The covering equation yields an étale coordinate there. -/
noncomputable section
set_option maxHeartbeats 65000
namespace JSP1045.Prym.Quad
open AlgebraicGeometry CategoryTheory Limits Scheme
open OAI.NumberTheory.Transcendence

variable {X Y : Scheme.{0}} {d : X.Raw}

lemma square_coord {p : Y ⟶ X} {x : Y} {w : Y.Os x}
    (hw : p.Coord x (fun _ : Unit => w)) (u : IsUnit w)
    (two : IsUnit (2 : Y.Os x)) (b : X.Os (p x)) :
    p.Coord x (fun _ : Unit => w^2 - p.mapOs x b) := by
  let r := RingHom.id (Y.Os x)
  have hm := hw.smoothAt
  refine ⟨hw.fpAt,(RingHom.formalCoord_iff_surjective_evalPi hm.formal
    hw.fpAt.essFiniteType r).mpr ?_⟩
  intro a
  obtain ⟨c,hc⟩ := (two.mul u).dvd (a := a ())
  obtain ⟨v,hv⟩ := hw.formal.surjective_evalPi r (fun _ => c)
  have e : v w = c := congrFun hv ()
  refine ⟨v,funext fun i => ?_⟩
  cases i
  rw [RingHom.Tangent.evalPi_apply,map_sub,sq,v.leibniz,e,v.base,sub_zero,hc]
  change w * c + w * c = 2 * w * c
  rw [mul_assoc,two_mul]

abbrev space (X : Scheme.{0}) := 𝔸(Unit; X)
abbrev down (X : Scheme.{0}) : space X ⟶ X := 𝔸(Unit; X) ↘ X
abbrev varY (X : Scheme.{0}) : (space X).Raw := AffineSpace.raw X ()
def polynomial (d : X.Raw) := varY X ^ 2 - (down X).rawMap d

lemma chart_var (x : space X) : (down X).Chart x (fun _ : Unit => varY X x) :=
  AffineSpace.chart x

lemma standard (hd : (1 : X.Line).Reg d) :
    ∃ (V : Scheme.{0}) (i : V ⟶ space X), i.IsHypersurface (polynomial d) ∧
      RootUniversal 1 d (i ≫ down X) (i.rawMap (varY X)) := by
  have hw : (1 : (space X).Line).Reg (varY X) :=
    fun x => (AffineSpace.regAt_raw _ _).line
  have hr : (1 : (space X).Line).Reg (polynomial d) :=
    (show (1 : (space X).Line).Reg (varY X ^ 2) by simpa using hw.pow 2).sub
      (by simpa using hd.pull (down X))
  obtain ⟨V,i,hi⟩ := hr.exists_isHypersurface
  have := hi.closed
  refine ⟨V,i,hi,⟨by simpa using hw.pull i,?_⟩,?_,?_⟩
  · simpa only [polynomial,map_sub,map_pow,sub_eq_zero,Hom.comp_rawMap,
      RingHom.comp_apply] using hi.eq_zero
  · intro Z q z hz
    have reg := hz.reg
    rw [map_one] at reg
    obtain ⟨b,he,hb⟩ := AffineSpace.exists_hom_raw q (fun _ : Unit => z)
      (fun _ x _ => (reg x).scheme)
    obtain ⟨a,ha⟩ := hi.lift b (by
      rw [polynomial,map_sub,map_pow,varY,hb,← RingHom.comp_apply,← Hom.comp_rawMap]
      change z^2 - (b ≫ 𝔸(Unit; X) ↘ X).rawMap d = 0
      rw [he,hz.sq,sub_self])
    refine ⟨a,by rw [← Category.assoc,ha];exact he,?_⟩
    rw [← RingHom.comp_apply,← Hom.comp_rawMap,ha]
    exact hb ()
  · intro Z a b he hv
    rw [← cancel_mono i]
    exact AffineSpace.hom_ext_raw (by simpa [down] using he)
      (fun _ => by simpa only [Hom.comp_rawMap,RingHom.comp_apply] using hv)

end JSP1045.Prym.Quad
#print axioms JSP1045.Prym.Quad.standard
#print axioms JSP1045.Prym.Quad.square_coord
