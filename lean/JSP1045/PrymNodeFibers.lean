import JSP1045.PrymGraphCountAt
import JSP1045.PrymNearNodes
import JSP1045.PrymLoopRetained

/-! Topological data at the given point, without an extra genericity
condition. Compact nodes include the images of the surviving open nodes. -/
noncomputable section
set_option maxHeartbeats 330000
namespace JSP1045.Prym.NodeOrbit.Family
open AlgebraicGeometry CategoryTheory Scheme SFT Function
open OAI.NumberTheory.Transcendence Cell Betti PeriodBounds.MarkedSystems
open PeriodBounds.GeometricFamilies Central
variable {K J T : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} (F : Family (K := K) M)
    (dim : ∀ i, X.U.π.rdim i = 1)

include dim in
theorem full_finite (D : F.CompleteSplit) (s : (Sp F.a.J.A).pt ℂ) :
    Finite ((nodes (X := F.Z.bar) D F.m.transverse.sr).pt s) := by
  have : DiscreteTopology ((node D F.m.transverse.sr ≫ F.Z.bar.π).An s) :=
    F.full_discrete D dim s
  have := (excision D F.m.transverse.sr).closed
  have : IsClosedImmersion (node D F.m.transverse.sr) :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (square D F.m.transverse.sr) inferInstance
  have := IsProjective.isProper F.Z.bar.π
  exact (show Finite ((node D F.m.transverse.sr ≫ F.Z.bar.π).An s) from
    finite_of_compact_of_discrete)

include dim in
theorem open_finite_discrete (E : F.Split) (s : (Sp F.a.J.A).pt ℂ) :
    Finite ((nodes (X := F.Z.U) E F.regular).pt s) ∧
    DiscreteTopology ((nodes (X := F.Z.U) E F.regular).pt s) := by
  let Y := nodes (X := F.Z.U) E F.regular
  obtain ⟨et,pr⟩ := F.projective_nodes dim E
  have := IsProjective.isProper Y.π
  have : Scheme.IsSeparated Y.X := by
    rw [Scheme.isSeparated_iff,← Limits.terminal.comp_from Y.π]
    infer_instance
  exact ⟨(cover Y).finite s,((cover Y).covering s).discreteTopology_fiber⟩

include dim in
theorem node_fibers (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero))))
    (D : F.CompleteSplit) (E : F.Split)
    {j : total (X := F.Z.U) E F.regular ⟶ total (X := F.Z.bar) D F.m.transverse.sr}
    (h : Over D F.m.transverse.sr F.Z.j.hom E j.hom)
    (u : Pass J F.a.J) {Y : SchFT J.A}
    (t : Cart (Sp.map u.ψ) Y (nodes (X := F.Z.U) E F.regular))
    (pu : u.Pointed) (nt : Nontrivial (Y.pt (J.seat J.a))) (q : Pass T F.a.J) (x : T.Pt) :
    PathConnectedSpace (F.Z.bar.pt (F.targetMap q x)) ∧
    Nonempty ((nodes (X := F.Z.bar) D F.m.transverse.sr).pt (F.targetMap q x)) ∧
    DiscreteTopology ((nodes (X := F.Z.bar) D F.m.transverse.sr).pt (F.targetMap q x)) ∧
    Finite ((nodes (X := F.Z.bar) D F.m.transverse.sr).pt (F.targetMap q x)) ∧
    Nonempty ((nodes (X := F.Z.U) E F.regular).pt (F.targetMap q x)) ∧
    Finite ((nodes (X := F.Z.U) E F.regular).pt (F.targetMap q x)) ∧
    DiscreteTopology ((nodes (X := F.Z.U) E F.regular).pt (F.targetMap q x)) := by
  have : Nontrivial ((nodes (X := F.Z.U) E F.regular).pt (F.targetMap q x)) :=
    F.nodes_at dim E u t pu nt (q.pt x)
  exact ⟨(F.lifting_fibers pc (q.pt x)).2.1,
    nodes_enlarge D F.m.transverse.sr F.Z.j E (j := j) h (F.targetMap q x),
    F.full_discrete D dim _, F.full_finite dim D _, inferInstance,
    F.open_finite_discrete dim E _⟩

end JSP1045.Prym.NodeOrbit.Family
#print axioms JSP1045.Prym.NodeOrbit.Family.node_fibers
