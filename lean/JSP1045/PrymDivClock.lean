import JSP1045.PrymDivSplit

/-! The two local alternatives at a zero of the pencil. -/
noncomputable section
set_option maxHeartbeats 90000
namespace JSP1045.Prym.BranchSystem
open AlgebraicGeometry CategoryTheory Scheme Set Filter Topology
open OAI.NumberTheory.Transcendence Analytic MumfordTate.M.Pencil Betti

lemma isOpenEmbedding_view {R : Type} [CommRing R] {X : SchFT R} {Y : SchFT ℂ}
    {L : X.X.Line} {s h : X.X.Raw} (W : BranchSystem L s h X.π)
    {σ : R →+* ℂ} (b : SFT.Cart (Sp.map σ) Y X) (v : W.ι → ℂ) :
    IsOpenEmbedding (W.view b v) := by
  have e : (Sp.map σ).pt (Sp.pt (RingHom.id ℂ)) = Sp.pt σ := by simp
  exact (b.pb.anHomeomorph e).isOpenEmbedding.comp
    (((W.pull b.pb).inc v).isOpenEmbedding_pt _)

variable {X : SchFT ℂ} {L : X.X.Line} {s h : X.X.Raw} {W : BranchSystem L s h X.π}
    {u v : W.ι → ℂ} {x : (W.away v).ratPt}

lemma Pencil.morseAt [Smooth X.π] (p : W.Pencil u v)
    (hd : ∀ z, X.π.rdim z = 1) (hx : x ∈ W.critical u v) :
    MorseAt 1 (W.time u v) x := by
  have : Smooth (W.away v).π := by rw [← (W.inc v).over]; infer_instance
  have dim (z : (W.away v).X) : (W.away v).π.rdim z = 1 := by
    rw [← (W.inc v).over,Hom.rdim_comp,Hom.rdim_of_etale,hd,zero_add]
  exact MumfordTate.M.Pencil.morseAt (f := (W.away v).π)
    (s := Sp.pt (RingHom.id ℂ)) x (Hom.smoothAt _ _) (dim _)
    ((W.ratio_reg u v).neg _ trivial) (p.time.morse _ hx)

lemma eval_line_zero_iff (W : BranchSystem L s h X.π)
    (u v : W.ι → ℂ) (x : (W.away v).ratPt) (t : ℂ) :
    ((W.inc v).pt x).val.eval (W.sectionAt (u + t • v)) = 0 ↔ t = W.time u v x := by
  change ((W.inc v).hom.pt x.val).eval _ = 0 ↔ _
  rw [pt.eval_pt,W.ratio_line,map_mul,map_add,Hom.eval_spCoord,x.property,
    Sp.toRingHom_pt,RingHom.id_apply,mul_eq_zero,or_iff_left
      (((W.denom v).isUnit.map x.val.eval).ne_zero),time,map_neg,add_eq_zero_iff_neg_eq,eq_comm]

lemma coord_time (W : BranchSystem L s h X.π) [Smooth X.π]
    {u v : W.ι → ℂ} {x : (W.away v).ratPt} {t : ℂ}
    (he : t = W.time u v x) (hn : x ∉ W.critical u v) :
    X.π.Coord ((W.inc v).hom x.val.support)
      (fun _ : Unit => W.sectionAt (u + t • v) ((W.inc v).hom x.val.support)) := by
  apply Hom.Coord.of_open
  rw [(W.inc v).over]
  have : Smooth (W.away v).π := by rw [← (W.inc v).over]; infer_instance
  let a := W.sectionAt (u + t • v)
  apply ((Hom.smoothAt (W.away v).π _).coord_unit_iff x.val ((W.inc v).hom.rawMap a)).mpr
  intro hc
  have hz : x.val.eval (W.ratio u v + (W.away v).π.spCoord t) = 0 := by
    rw [map_add,Hom.eval_spCoord,x.property,Sp.toRingHom_pt,RingHom.id_apply,he,time,
      map_neg,add_neg_cancel]
  apply hn
  apply Hom.critical_neg.mpr
  intro d
  have h := hc d
  dsimp only [a] at h
  rw [W.ratio_line,Hom.Tangent.raw_mul,hz,Hom.Tangent.raw_add,
    Hom.spCoord_def,Hom.Tangent.raw_base,add_zero,zero_mul,zero_add] at h
  exact (mul_eq_zero.mp h).resolve_left (((W.denom v).isUnit.map x.val.eval).ne_zero)

end JSP1045.Prym.BranchSystem
#print axioms JSP1045.Prym.BranchSystem.Pencil.morseAt
#print axioms JSP1045.Prym.BranchSystem.coord_time
