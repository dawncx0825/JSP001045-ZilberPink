import JSP1045.PrymDivGerm

/-! The full double cover has only ordinary nodes on the central face.
The smooth locus is taken over the whole base. The node chart is
relative to the axes of the étale parameter chart. -/
noncomputable section
set_option maxHeartbeats 180000
namespace JSP1045.Prym.WholeCover
open AlgebraicGeometry CategoryTheory Scheme
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi

variable {K J : Hall} {X : Scheme.{0}} {π : X ⟶ Sp K.A}
    {L : X.Line} {s h : X.Raw} {W : BranchSystem L s h π} {u : Pass J K}
    {C : FreeBase (hallChart J) W.ι} (F : WholeCover W u C)
    {z : F.curve.X}

private lemma noetherian : IsLocallyNoetherian F.Y := by
  have : IsNoetherianRing C.Y.A := Algebra.FiniteType.isNoetherianRing J.E _
  exact LocallyOfFiniteType.isLocallyNoetherian F.p

lemma time_zero (ht : C.t ∈ (F.curve.π z).asIdeal) :
    ¬ IsUnit (F.time (F.D.p z)) := by
  intro hu
  exact (Sp.raw_unit_iff _ _).mp ((isUnit_map_iff (F.p.mapOs (F.D.p z)) _).mp hu) ht

lemma off_node (ht : C.t ∈ (F.curve.π z).asIdeal)
    (hs : IsUnit (F.q.rawMap s (F.D.p z))) : F.curve.π.SmoothAt z := by
  have := F.noetherian
  have uh : IsUnit (F.disc (F.D.p z)) := (Node.unit_iff (F.time_zero ht)).mpr hs
  exact (F.D.universal.etale (z := z) F.reg uh (C.two_unit F.p _)).smoothAt.comp
    (F.p.smoothAt _)

lemma node (ht : C.t ∈ (F.curve.π z).asIdeal)
    (hs : ¬ IsUnit (F.q.rawMap s (F.D.p z))) :
    (F.curve.π ≫ C.forget).Coord z (Node.cross
      ((F.D.y - F.D.p.rawMap (F.q.rawMap s)) z) ((F.D.y + F.D.p.rawMap (F.q.rawMap s)) z)) ∧
      (F.curve.π ≫ C.forget).rdim z = (F.p ≫ C.forget).rdim (F.D.p z) := by
  have := F.noetherian
  obtain ⟨uh,cs⟩ := F.transverse.simple _ hs
  have a := F.D.universal.node (z := z) F.reg (F.time_zero ht) hs uh (C.two_unit F.p _)
    (cs.comp (C.time_chart _).coord)
  rw [show F.curve.π ≫ C.forget = F.D.p ≫ F.p ≫ C.forget from Category.assoc F.D.p F.p C.forget]
  exact a

variable [Smooth π]

theorem framed (hd : ∀ x, π.rdim x = 1) (ht : C.t ∈ (F.curve.π z).asIdeal)
    (hs : ¬ IsUnit (F.q.rawMap s (F.D.p z))) :
    ∃ n : NodeFrame (F.curve.π ≫ C.forget) F.flip.hom (F.curve.π.spCoord C.t) z,
    ∃ g : F.D.Y.Raw, IsUnit g ∧ n.a = g * (F.D.y - F.D.p.rawMap (F.q.rawMap s)) ∧
      n.b = g * (-(F.D.y + F.D.p.rawMap (F.q.rawMap s))) := by
  obtain ⟨hc,hr⟩ := F.node ht hs
  have ch := hc.chart (by
    rw [hr,(F.p.smoothAt _).rdim_comp (C.time_chart _).smoothAt,
      (C.time_chart _).rdim_eq,Scheme.Hom.rdim_baseChange F.pb,hd]
    simp)
  change ((F.D.p ≫ F.p) ≫ C.forget).Chart z _ at ch
  rw [Category.assoc] at ch
  have a := Node.frame F.D (z := z) F.transverse.sr F.transverse.hr
    (C.combine_reg F.p C.k (fun i => (W.pull F.pb).gen.reg i))
    (F.p.regAt_spCoord _ _) (F.time_zero ht) hs (F.transverse.simple _ hs).1 ch
  rw [← Category.assoc,← Scheme.Hom.comp_spCoord] at a
  exact a

theorem frame (hd : ∀ x, π.rdim x = 1) (ht : C.t ∈ (F.curve.π z).asIdeal)
    (hs : ¬ IsUnit (F.q.rawMap s (F.D.p z))) :
    Nonempty (NodeFrame (F.curve.π ≫ C.forget) F.flip.hom (F.curve.π.spCoord C.t) z) :=
  ⟨(F.framed hd ht hs).choose⟩

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.off_node
#print axioms JSP1045.Prym.WholeCover.framed
