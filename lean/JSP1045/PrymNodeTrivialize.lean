import JSP1045.PrymDivWholeNode

/-! Track the local frame on the quotient curve. The difference of
the two exchanged coordinates is twice the root in that frame. -/
noncomputable section
set_option maxHeartbeats 160000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Scheme
open OAI.NumberTheory.Transcendence LineBundle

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

theorem framed_root (hs : L.Reg s) (hh : (L^2).Reg h) (hv : (L^2).Reg v)
    (rt : X.RegAt (D.p z) t)
    (nt : ¬ IsUnit (t (D.p z))) (ns : ¬ IsUnit (s (D.p z))) (uh : IsUnit (h (D.p z)))
    (chart : (D.p ≫ f).Chart z (cross ((D.y - D.p.rawMap s) z) ((D.y + D.p.rawMap s) z))) :
    ∃ n : NodeFrame (D.p ≫ f) D.universal.deck (D.p.rawMap t) z,
    ∃ v : X.Raw, (L⁻¹).RegAt (D.p z) v ∧ IsUnit v ∧
      n.a - n.b = 2 * D.p.rawMap v * D.y := by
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
    ?_,?_,?_,?_,kd _⟩,(u⁻¹).val,hu.inv,(u⁻¹).isUnit,?_⟩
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

  · change g * (D.y - D.p.rawMap s) - g * (-(D.y + D.p.rawMap s)) = 2 * g * D.y
    ring

end Node
end JSP1045.Prym

namespace JSP1045.Prym.WholeCover
open AlgebraicGeometry CategoryTheory Scheme
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi

variable {K J : Hall} {X : Scheme.{0}} {π : X ⟶ Sp K.A}
    {L : X.Line} {s h : X.Raw} {W : BranchSystem L s h π} {u : Pass J K}
    {C : FreeBase (hallChart J) W.ι} (F : WholeCover W u C)
    {z : F.curve.X}

variable [Smooth π]

theorem local_root (hd : ∀ x, π.rdim x = 1) (ht : C.t ∈ (F.curve.π z).asIdeal)
    (hs : ¬ IsUnit (F.q.rawMap s (F.D.p z))) :
    ∃ n : NodeFrame (F.curve.π ≫ C.forget) F.flip.hom (F.curve.π.spCoord C.t) z,
    ∃ v : F.Y.Raw, ((F.q.lineMap L)⁻¹).RegAt (F.D.p z) v ∧ IsUnit v ∧
      n.a - n.b = ((2 : F.D.Y.Raw) * F.D.p.rawMap v * F.D.y : F.D.Y.Raw) := by
  obtain ⟨hc,hr⟩ := F.node ht hs
  have ch := hc.chart (by
    rw [hr,(F.p.smoothAt _).rdim_comp (C.time_chart _).smoothAt,
      (C.time_chart _).rdim_eq,Scheme.Hom.rdim_baseChange F.pb,hd]
    simp)
  change ((F.D.p ≫ F.p) ≫ C.forget).Chart z _ at ch
  rw [Category.assoc] at ch
  have a := Node.framed_root F.D (z := z) F.transverse.sr F.transverse.hr
    (C.combine_reg F.p C.k (fun i => (W.pull F.pb).gen.reg i))
    (F.p.regAt_spCoord _ _) (F.time_zero ht) hs (F.transverse.simple _ hs).1 ch
  rw [← Category.assoc,← Scheme.Hom.comp_spCoord] at a
  exact a

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.local_root
