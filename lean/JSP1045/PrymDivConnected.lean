import JSP1045.PrymDivExact
import JSP1045.PrymSeparate
import JSP1045.SliceConnected
import JSP1045.PrymDivSync

/-! At any point of the marked star, extract the complex base curve,
a linked pencil on it and the corresponding model of the double cover. -/
noncomputable section
namespace JSP1045.Prym.MarkedSmoothing
open AlgebraicGeometry CategoryTheory Scheme SFT Filter
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Analytic

variable {K : Hall} {X : SNC K.A} {I : Type}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ} (Z : MarkedSmoothing X z N)

lemma bar_dim (hd : ∀ x, X.U.π.rdim x = 1) (x) : Z.Z.bar.π.rdim x = 1 :=
  (Scheme.Hom.rdim_baseChange Z.a.bar.pb x).trans (compact_dim X hd _)

lemma bar_conn (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero)))) (y : Z.B.Pt) :
    ConnectedSpace (Z.Z.bar.π.An (Z.B.seat y)) := by
  have := HallTile.snc_connected X pc (Z.g.pt y)
  have := SFT.pathConnectedSpace_pt_of_snc X.snc X.j
    (fun x => (X.range x).mpr) (K.seat (Z.g.pt y))
  let h := Z.a.bar.pb.anHomeomorph (Z.g.seat y)
  exact h.symm.surjective.connectedSpace h.symm.continuous

lemma bar_noetherian : IsLocallyNoetherian Z.Z.bar.X := by
  have : IsNoetherianRing Z.B.A := Algebra.FiniteType.isNoetherianRing Z.B.E _
  exact LocallyOfFiniteType.isLocallyNoetherian Z.Z.bar.π

abbrev slicePoint (x : Z.C.star.U.Pt) := Z.u.pt (Z.C.origin x)
abbrev slab (x : Z.C.star.U.Pt) := Z.Z.bar.cart (Sp.map (Z.slicePoint x).toRingHom)

private lemma pick_two {ι k : Type} [Field k] [Infinite k] {P : (ι → k) → (ι → k) → Prop}
    (h : ∀ᶠ v in generalCoefficients ι k, ∀ᶠ u in generalCoefficients ι k, P u v) :
    ∃ u v, P u v := by
  obtain ⟨v,hv⟩ := h.exists
  obtain ⟨u,p⟩ := hv.exists
  exact ⟨u,v,p⟩

lemma pick [Connectivity] (hd : ∀ x, X.U.π.rdim x = 1)
    (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero)))) (x : Z.C.star.U.Pt) :
    ∃ (u v : Z.W.ι → ℂ) (i : Z.W.ι), v i ≠ 0 ∧ (Z.W.pull (Z.slab x).pb).Linked u v := by
  have : ConnectedSpace (Z.Z.bar.π.An (Sp.pt (Z.slicePoint x).toRingHom)) :=
    Z.bar_conn pc _
  obtain ⟨u,v,p⟩ := pick_two (P := (Z.W.pull (Z.slab x).pb).Linked)
    (Z.W.general_linked_at (Z.slab x) (Z.bar_dim hd))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp p.direction
  exact ⟨u,v,i,hi,p⟩

end JSP1045.Prym.MarkedSmoothing
#print axioms JSP1045.Prym.MarkedSmoothing.pick
