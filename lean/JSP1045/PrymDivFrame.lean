import JSP1045.PrymDivAffine

/-! Trivialization by a local frame identifies the projective construction
with Spec of the explicit free algebra, even over nonreduced bases. -/
noncomputable section
set_option maxHeartbeats 65000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence

variable {X Y : Scheme.{0}} {L : X.Line} {d : X.Raw} {p : Y ⟶ X} {y : Y.Raw}

lemma RootUniversal.inFrame (h : RootUniversal L d p y)
    (u : X.Rawˣ) (hu : L.Reg u.val) :
    RootUniversal 1 ((u⁻¹).val^2 * d) p (p.rawMap (u⁻¹).val * y) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · simpa using (hu.inv.pull p).mul h.reg
  · rw [mul_pow,h.sq,map_mul,map_pow]
  · intro Z q z hz
    have hr : Root L d q (q.rawMap u.val * z) := by
      refine ⟨by simpa using (hu.pull q).mul hz.reg,?_⟩
      rw [mul_pow,hz.sq,← map_pow,← map_mul,← mul_assoc,← mul_pow,Units.mul_inv,one_pow,one_mul]
    obtain ⟨a,ea,ey⟩ := h.lift _ _ hr
    refine ⟨a,ea,?_⟩
    rw [map_mul,ey,← RingHom.comp_apply,← Scheme.Hom.comp_rawMap,ea,
      ← mul_assoc,← map_mul,Units.inv_mul,map_one,one_mul]
  · intro Z a b e he
    apply h.unique a b e
    rw [map_mul,map_mul,← RingHom.comp_apply,← Scheme.Hom.comp_rawMap,
      ← RingHom.comp_apply,← Scheme.Hom.comp_rawMap,e] at he
    exact ((u⁻¹).isUnit.map (b ≫ p).rawMap).mul_right_inj.mp he

lemma frame_near (L : X.Line) (x : X) :
    ∃ (R : CommRingCat.{0}) (j : Sp R ⟶ X), IsOpenImmersion j ∧
      x ∈ Set.range j ∧ ∃ u : (Sp R).Rawˣ, (j.lineMap L).Reg u.val := by
  obtain ⟨u,hu⟩ := L.exists_frame' x
  obtain ⟨U,hx,hU⟩ := hu.exists_regOn
  obtain ⟨R,g,_,z,hz⟩ := Scheme.exists_Spec_apply_eq (X := U) ⟨x,hx⟩
  let j := g ≫ (show X.Opens from U).ι
  exact ⟨R,j,inferInstance,⟨z,congrArg Subtype.val hz⟩,Units.map j.rawMap.toMonoidHom u,
    fun w => (hU (show j w ∈ U from (g w).property)).pull j w⟩

namespace RootUniversal

lemma affineChart {R : Type} [CommRing R]
    {L : (Sp R).Line} {d : (Sp R).Raw} {p : Y ⟶ Sp R}
    (h : RootUniversal L d p y) (hd : (L^2).Reg d)
    (u : (Sp R).Rawˣ) (hu : L.Reg u.val) :
    ∃ (a : R) (e : Y ≅ Sp (Quad.Ring a)),
      Sp.raw a = (u⁻¹).val ^ 2 * d ∧ e.hom ≫ Quad.pi a = p ∧
      e.hom.rawMap (Quad.root a) = p.rawMap (u⁻¹).val * y := by
  have hr : (1 : (Sp R).Line).Reg ((u⁻¹).val^2 * d) := by
    simpa using (hu.inv.pow 2).mul hd
  obtain ⟨a,ha⟩ := Sp.exists_raw _ (fun x _ => (hr x).scheme)
  have k := h.inFrame u hu
  rw [← ha] at k
  exact ⟨a,(Quad.universal a).equiv k,ha,
    (Quad.universal a).map_p k.toRoot,(Quad.universal a).rawMap_map k.toRoot⟩

end RootUniversal
end JSP1045.Prym
#print axioms JSP1045.Prym.RootUniversal.affineChart
