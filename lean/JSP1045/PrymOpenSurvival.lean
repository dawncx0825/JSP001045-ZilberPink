import JSP1045.PrymOpenFiber
import JSP1045.PrymNearOpenProbe
import JSP1045.PrymRightTransfer
import JSP1045.PrymGraphPortion
import JSP1045.PrymStarFace

/-! An actual nonzero class in the graph part of the open comparison
lifted to the graph part of the completed family. -/
noncomputable section
set_option maxHeartbeats 620000
namespace JSP1045.Prym.NodeOrbit.Family
open AlgebraicGeometry CategoryTheory Scheme SFT Function Set
open OAI.NumberTheory.Transcendence Cell Betti PeriodBounds.MarkedSystems
open Central OpenBundle MarkedSmoothing Near

variable {K : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    {D : F.CompleteSplit} {E : F.Split}
    {L T : Hall} {Y : SNC L.A} {ι : Type} {y : ι → (base (Sp L.A) ⟶ Y.U)}
    {n : ℕ} {Z : MarkedSmoothing Y y n} {A : WholeCover Z.W Z.u Z.C}
    {o : Hom T Z.C.Y.H} {q : Pass T F.a.J}
    {D' : Z.CompactSplit} {B : A.Face Z.m.transverse.sr D' o.ψ}
    {k : Cart (Sp.map q.ψ) B.Z F.Z.bar}
    {c : Common k D F.m.transverse.sr B.E (Z.m.transverse.sr.pull B.b.hom)}
    (R : F.Landing D E Z A o q B k c)
    {x : T.Pt} {ax : Z.TimeAxis} (center : ax.y.val = Z.C.Y.H.seat (o.pt x))

lemma full_discrete (F : Family (K := K) M) (D : F.CompleteSplit)
    (dim : ∀ i, X.U.π.rdim i = 1) (t : (Sp F.a.J.A).pt ℂ) :
    DiscreteTopology ((nodes (X := F.Z.bar) D F.m.transverse.sr).pt t) := by
  have hd : ∀ x, F.Z.bar.π.rdim x = 1 := compact_dim F.Z (Star.face_dim (F := F) dim)
  have := (excision D F.m.transverse.sr).closed
  have : IsClosedImmersion (node D F.m.transverse.sr) :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (square D F.m.transverse.sr) inferInstance
  have two := two_raw (K := F.a.J) _ (node D F.m.transverse.sr ≫ F.Z.bar.π)
  have eq := (agree D (node D F.m.transverse.sr) F.m.transverse.sr two).mp
    (square D F.m.transverse.sr).w
  exact F.m.transverse.discrete hd _ eq t

namespace Landing

variable {E₀ : Z.Split} {f₀ : C(T.Pt,(Sp Z.B.A).pt ℂ)}
    (U : R.face.Probe E₀ f₀ x) (empty : Z.deleted A U.full.axis.a = ∅)

theorem survives (dim : ∀ i, X.U.π.rdim i = 1)
    (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero))))
    (nt : Nontrivial ((nodes (X := F.Z.U) E F.regular).pt (F.targetMap q x)))
    {ε : ℝ} (J : U.Test ε) :
    ∃ (z : Z.relAt E₀ (f₀ x))
      (w : (Cell.pair (glue (X := F.Z.U) E F.regular)).HB (F.targetMap q x) ℚ 1),
      forgetB _ ℚ 1 (glue E₀ Z.reg) z = 0 ∧ forgetB _ ℚ 1 (glue E F.regular) w = 0 ∧
      w ≠ 0 ∧ J.Rel (J.S (moved E₀ Z.reg (f₀ x) (U.full.g.trans (Corners.unpunctured _ empty)) z))
        (moved E F.regular (F.targetMap q x) U.g w) := by
  let t := F.targetMap q x
  have := F.full_discrete D dim t
  have := HallTile.snc_connected X pc (F.a.proj.pt (q.pt x))
  let f := F.b.U.ptHomeo (F.a.proj.toHom.seat (q.pt x))
  have : PathConnectedSpace (F.Z.U.pt t) := f.symm.surjective.pathConnectedSpace f.symm.continuous
  obtain ⟨x₁,x₂,h⟩ := @exists_pair_ne _ nt
  have := (excision E F.regular).closed
  have : IsClosedImmersion (node E F.regular) :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) (square E F.regular) inferInstance
  have ne : F.Z.j.an t ((glue E F.regular).an t x₁) ≠ F.Z.j.an t ((glue E F.regular).an t x₂) :=
    fun e => h (Subtype.ext ((node E F.regular).pt_injective
      (F.Z.j.hom.pt_injective (congrArg Subtype.val e))))
  obtain ⟨v,w,hv,hw,nw,rel⟩ := survival_rel D F.m.transverse.sr F.Z.j E (j := R.j)
    R.co t (R.full U.full.center) U.g (R.opens U.full.center) ne
    (PathConnectedSpace.somePath _ _) J
  obtain ⟨z,hz,hz'⟩ := transfer_graph D F.m.transverse.sr t E₀ Z.reg (f₀ x)
    (R.full U.full.center) (U.full.g.trans (Corners.unpunctured _ empty))
    (A.flipAt U.full.axis.a 0) (R.full_deck U.full.center)
    (fun a => Subtype.ext (U.full.deck a)) (R.right_transfer U.full empty) v hv
  exact ⟨z,w,hz,hw,nw,by rw [hz']; exact rel⟩

end Landing
end JSP1045.Prym.NodeOrbit.Family
#print axioms JSP1045.Prym.NodeOrbit.Family.Landing.survives
