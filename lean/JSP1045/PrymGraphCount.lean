import JSP1045.PrymGraphNodeDimension
import JSP1045.PrymOpenSurvival
import JSP1045.PrymOpenReady

/-! Kernel dimensions on the open curve and its given smooth
completion, expressed as cardinalities of the actual nodes. -/
noncomputable section
set_option maxHeartbeats 320000
namespace JSP1045.Prym.NodeOrbit.Family
open AlgebraicGeometry CategoryTheory Scheme SFT Function Set Module
open OAI.NumberTheory.Transcendence Cell Betti PeriodBounds.MarkedSystems
open PeriodBounds.GeometricFamilies Central

variable {K : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} (F : Family (K := K) M)
    (D : F.CompleteSplit) (E : F.Split)
    (dim : ∀ i, X.U.π.rdim i = 1)
    (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero))))
    (x : F.a.J.Pt)

include dim pc in
theorem count_open [Nonempty ((nodes (X := F.Z.U) E F.regular).pt (F.a.J.seat x))] :
    finrank ℚ (LinearMap.ker (forgetB (F.a.J.seat x) ℚ 1 (glue E F.regular))) + 1 =
      Nat.card ((nodes (X := F.Z.U) E F.regular).pt (F.a.J.seat x)) := by
  let Y := nodes (X := F.Z.U) E F.regular
  obtain ⟨et,pr⟩ := F.projective_nodes dim E
  have := IsProjective.isProper Y.π
  have : Scheme.IsSeparated Y.X := by
    rw [Scheme.isSeparated_iff,← Limits.terminal.comp_from Y.π]
    infer_instance
  have : Finite (Y.pt (F.a.J.seat x)) := (cover Y).finite _
  have : DiscreteTopology (Y.pt (F.a.J.seat x)) := ((cover Y).covering _).discreteTopology_fiber
  have := HallTile.snc_connected X pc (F.a.proj.pt x)
  let f := F.b.U.ptHomeo (F.a.proj.toHom.seat x)
  have : PathConnectedSpace (F.Z.U.pt (F.a.J.seat x)) :=
    f.symm.surjective.pathConnectedSpace f.symm.continuous
  exact forget_dimension _ _

include dim pc in
theorem count_full [Nonempty ((nodes (X := F.Z.bar) D F.m.transverse.sr).pt (F.a.J.seat x))] :
    finrank ℚ (LinearMap.ker (forgetB (F.a.J.seat x) ℚ 1 (glue D F.m.transverse.sr))) + 1 =
      Nat.card ((nodes (X := F.Z.bar) D F.m.transverse.sr).pt (F.a.J.seat x)) := by
  have : PathConnectedSpace (F.Z.bar.pt (F.a.J.seat x)) := HallTile.snc_connected (completed F.Z) (F.completed_conn pc) x
  have disc := F.full_discrete D dim (F.a.J.seat x)
  have : DiscreteTopology ((node D F.m.transverse.sr ≫ F.Z.bar.π).An (F.a.J.seat x)) := disc
  have := (excision D F.m.transverse.sr).closed
  have : IsClosedImmersion (node D F.m.transverse.sr) :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (square D F.m.transverse.sr) inferInstance
  have := IsProjective.isProper F.Z.bar.π
  have : Finite ((node D F.m.transverse.sr ≫ F.Z.bar.π).An (F.a.J.seat x)) :=
    finite_of_compact_of_discrete
  have : Finite ((nodes (X := F.Z.bar) D F.m.transverse.sr).pt (F.a.J.seat x)) := this
  exact forget_dimension _ _

end JSP1045.Prym.NodeOrbit.Family
#print axioms JSP1045.Prym.NodeOrbit.Family.count_open
#print axioms JSP1045.Prym.NodeOrbit.Family.count_full
