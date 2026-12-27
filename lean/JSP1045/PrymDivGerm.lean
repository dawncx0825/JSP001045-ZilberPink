import JSP1045.PrymDivWhole
import JSP1045.PrymSaturated

/-! In a frame pulled back from the quotient the deck involution
exchanges the two coordinates exactly. The unit multiplying time
is invariant under the same involution. -/
noncomputable section
set_option maxHeartbeats 160000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Scheme
open OAI.NumberTheory.Transcendence LineBundle

structure NodeFrame {Y S : Scheme.{0}} (f : Y ⟶ S) (d : Y ⟶ Y) (t : Y.Raw) (z : Y) where
  a : Y.Raw
  b : Y.Raw
  c : Y.Raw
  ra : Y.RegAt z a
  rb : Y.RegAt z b
  rc : Y.RegAt z c
  na : ¬ IsUnit (a z)
  nb : ¬ IsUnit (b z)
  uc : IsUnit (c z)
  chart : f.Chart z (Node.cross (a z) (b z))
  eqn : a * b = t * c
  da : d.rawMap a = b
  db : d.rawMap b = a
  dc : d.rawMap c = c

namespace Node
private lemma pair_span {R : Type} [CommRing R] (a b u : R) (hu : IsUnit u) :
    Ideal.span (Set.range (cross (u*a) (u*(-b)))) = Ideal.span (Set.range (cross a b)) := by
  apply le_antisymm
  · let I := Ideal.span (Set.range (cross a b))
    have ha : a ∈ I := Ideal.subset_span ⟨Sum.inl (),rfl⟩
    have hb : b ∈ I := Ideal.subset_span ⟨Sum.inr (),rfl⟩
    rw [Ideal.span_le,Set.range_subset_iff]
    rintro (_ | _)
    · exact I.mul_mem_left _ ha
    · exact I.mul_mem_left _ (I.neg_mem hb)
  · let I := Ideal.span (Set.range (cross (u*a) (u*(-b))))
    have ha : u*a ∈ I := Ideal.subset_span ⟨Sum.inl (),rfl⟩
    have hb : u*(-b) ∈ I := Ideal.subset_span ⟨Sum.inr (),rfl⟩
    rw [Ideal.span_le,Set.range_subset_iff]
    rintro (_ | _)
    · exact (I.unit_mul_mem_iff_mem hu).mp ha
    · exact (I.neg_mem_iff).mp ((I.unit_mul_mem_iff_mem hu).mp hb)

variable {X S : Scheme.{0}} {L : X.Line} {s h t v : X.Raw} (D : DoubleCover L (disc s h t v))
    {z : D.Y} {f : X ⟶ S}

theorem frame (hs : L.Reg s) (hh : (L^2).Reg h) (hv : (L^2).Reg v)
    (rt : X.RegAt (D.p z) t)
    (nt : ¬ IsUnit (t (D.p z))) (ns : ¬ IsUnit (s (D.p z))) (uh : IsUnit (h (D.p z)))
    (chart : (D.p ≫ f).Chart z (cross ((D.y - D.p.rawMap s) z) ((D.y + D.p.rawMap s) z))) :
    ∃ n : NodeFrame (D.p ≫ f) D.universal.deck (D.p.rawMap t) z,
    ∃ g : D.Y.Raw, IsUnit g ∧ n.a = g * (D.y - D.p.rawMap s) ∧
      n.b = g * (-(D.y + D.p.rawMap s)) := by
  obtain ⟨u,hu⟩ := L.exists_frame' (D.p z)
  let g := D.p.rawMap (u⁻¹).val
  let r := h + t*v
  let c := D.p.rawMap ((u⁻¹).val^2 * r)
  have ug : IsUnit g := (u⁻¹).isUnit.map D.p.rawMap
  have ug' : IsUnit (g z) := ug.map (Pi.evalRingHom _ z)
  have rg : ((D.p.lineMap L)⁻¹).RegAt z g := by
    simpa [g] using hu.inv.pull D.p z
  have rr : (L^2).RegAt (D.p z) r := (hh _).add ((hv _).left_mul' rt)
  have rc : X.RegAt (D.p z) ((u⁻¹).val^2 * r) := by
    apply LineBundle.RegAt.scheme
    simpa using (hu.inv.pow 2).mul rr
  have uc : IsUnit (c z) := by
    rw [show c = g^2 * D.p.rawMap r by simp [g,c],Pi.mul_apply,Pi.pow_apply]
    exact (ug'.pow 2).mul ((D.p.isUnit_rawMap r z).mpr (unit_factor uh nt))
  have sy := (hs.pull D.p) z
  have ry := D.universal.reg z
  have na : ¬ IsUnit ((D.y - D.p.rawMap s) z) := (crossing D z ns nt uh).1
  have ny := mt (D.universal.toRoot.unit_iff z).mp (Quad.quad_sing (v := v (D.p z))
    (h := h (D.p z)) nt ns)
  have nb : ¬ IsUnit ((D.y + D.p.rawMap s) z) :=
    fun q => ns ((D.p.isUnit_rawMap _ _).mp ((IsLocalRing.isUnit_or_isUnit_of_isUnit_add q).resolve_left ny))
  have kd (a : X.Raw) : D.universal.deck.rawMap (D.p.rawMap a) = D.p.rawMap a := by
    rw [← RingHom.comp_apply,← Hom.comp_rawMap,D.universal.deck_p]
  refine ⟨⟨g * (D.y - D.p.rawMap s),g * (-(D.y + D.p.rawMap s)),c,?_,?_,?_,?_,?_,uc,
    ?_,?_,?_,?_,kd _⟩,g,ug,rfl,rfl⟩
  · apply LineBundle.RegAt.scheme
    simpa using rg.mul (ry.sub sy)
  · apply LineBundle.RegAt.scheme
    simpa using rg.mul (ry.add sy).neg
  · exact Scheme.RegAt.map _ _ rc
  · exact fun w => na (isUnit_of_mul_isUnit_right w)
  · intro w
    apply nb
    have t := isUnit_of_mul_isUnit_right (show IsUnit (g z * -((D.y + D.p.rawMap s) z)) from w)
    simpa only [neg_neg] using t.neg
  · apply Scheme.Hom.Coord.chart
    · exact chart.coord.of_same_span (Quad.unital na nb) (pair_span _ _ _ ug') (le_refl _)
    · exact chart.rdim_eq.le
  · rw [show c = g^2 * D.p.rawMap r by simp [g,c]]
    dsimp only [r]
    rw [map_add,map_mul]
    calc
      _ = -(g^2) * ((D.y - D.p.rawMap s) * (D.y + D.p.rawMap s)) := by ring
      _ = _ := by rw [node_eq D]; ring
  · dsimp only [g]
    rw [map_mul,kd,map_sub,D.universal.deck_y,kd]
    ring
  · dsimp only [g]
    rw [map_mul,kd,map_neg,map_add,D.universal.deck_y,kd]
    ring

end Node
end JSP1045.Prym
#print axioms JSP1045.Prym.Node.frame
