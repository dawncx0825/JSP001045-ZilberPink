import JSP1045.PrymDivSwitch

/-! At a central node of the family y² = s² − th − t²v the two factors
y − s and y + s are relative coordinates on the total space. -/
noncomputable section
set_option maxHeartbeats 80000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Limits Scheme
open OAI.NumberTheory.Transcendence Quad

variable {X Y S : Scheme.{0}} {L : X.Line} {s h t v : X.Raw} {p : Y ⟶ X}
    {y : Y.Raw} {z : Y} {f : X ⟶ S}

lemma Quad.pair_apply (a b : Y.Raw) (z : Y) :
    (fun j => pair a b j z) = pair (a z) (b z) := by
  funext j
  cases j <;> rfl

lemma Quad.map_pair (a b : X.Raw) (p : Y ⟶ X) (z : Y) :
    p.mapOs z ∘ pair (a (p z)) (b (p z)) = pair (p.rawMap a z) (p.rawMap b z) := by
  funext j
  cases j <;> rfl

lemma RootUniversal.node [IsLocallyNoetherian X] (H : RootUniversal L (Node.disc s h t v) p y)
    (hd : (L^2).Reg (Node.disc s h t v))
    (ht : ¬ IsUnit (t (p z))) (hs : ¬ IsUnit (s (p z))) (hh : IsUnit (h (p z)))
    (h2 : IsUnit (2 : X.Os (p z))) (hf : f.Coord (p z) (pair (t (p z)) (s (p z)))) :
    (p ≫ f).Coord z (pair ((y - p.rawMap s) z) ((y + p.rawMap s) z)) ∧
      (p ≫ f).rdim z = f.rdim (p z) := by
  have := (H.finite_flat hd).1
  obtain ⟨c⟩ := H.presentation hd z
  rw [← pair_apply]
  refine c.transfer _ (pair (c.w - c.π.rawMap s) (c.w + c.π.rawMap s)) hf.smoothAt ?_ ?_
  · rintro (_ | _)
    · change c.i.rawMap (c.w - c.π.rawMap s) = c.j.rawMap (y - p.rawMap s)
      rw [map_sub,map_sub,c.root,c.map]
    · change c.i.rawMap (c.w + c.π.rawMap s) = c.j.rawMap (y + p.rawMap s)
      rw [map_add,map_add,c.root,c.map]
  · have hy := mt (c.unit_iff.trans (H.toRoot.unit_iff z)).mp (quad_sing ht hs)
    rw [← c.base] at ht hs hh h2 hf
    have two : IsUnit (2 : c.A.Os (c.i c.v)) := by
      simpa only [map_ofNat] using h2.map (c.π.mapOs (c.i c.v))
    have ht' := mt (c.π.isUnit_rawMap t (c.i c.v)).mp ht
    have hs' := mt (c.π.isUnit_rawMap s (c.i c.v)).mp hs
    have hh' := (c.π.isUnit_rawMap h (c.i c.v)).mpr hh
    have hu := Node.unit_factor (c := c.π.rawMap v (c.i c.v)) hh' ht'
    have hc := c.chart.coord.comp hf
    rw [map_pair] at hc
    rw [pair_apply,Node.pull]
    exact hc.of_same_span (triple_proper ht' hs' hy)
      (node_switch two hu _ _) (by simp)

end JSP1045.Prym
#print axioms JSP1045.Prym.RootUniversal.node
