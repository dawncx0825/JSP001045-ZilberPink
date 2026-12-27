import JSP1045.PrymTowerPanel
import JSP1045.PrymNearReverse
import JSP1045.PrymOpenLanding

/-! The condition that two distinct nodes survive passes along every
point of the parameter space of the original pair. -/
noncomputable section
set_option maxHeartbeats 320000
namespace JSP1045.Prym.NodeOrbit
open AlgebraicGeometry CategoryTheory Function Set SFT
open OAI.NumberTheory.Transcendence Cell PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open Central

variable {K V : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} (F : Family (K := K) M)

lemma node_count (D : SchFT K.A) [Etale D.π] [IsProjective D.π]
    (h : Nontrivial (D.pt (K.seat K.a))) (x : K.Pt) :
    Nontrivial (D.pt (K.seat x)) := by
  have := IsProjective.isProper D.π
  have : Scheme.IsSeparated D.X := by
    rw [Scheme.isSeparated_iff,← Limits.terminal.comp_from D.π]
    infer_instance
  let p := (PathConnectedSpace.somePath K.a x).map K.seat.continuous
  letI : Nontrivial ↥(D.π.pt ⁻¹' {K.seat K.a}) := h
  exact ((cover D).covering.monodromy_bijective (.mk p)).1.nontrivial

lemma Family.nodes_at (dim : ∀ x, X.U.π.rdim x = 1)
    (E : F.Split) (e : Pass V F.a.J) {D : SchFT V.A}
    (t : Cart (Sp.map e.ψ) D (nodes (X := F.Z.U) E F.regular))
    (pe : e.Pointed) (nt : Nontrivial (D.pt (V.seat V.a))) (x : F.a.J.Pt) :
    Nontrivial ((nodes (X := F.Z.U) E F.regular).pt (F.a.J.seat x)) := by
  obtain ⟨et,pr⟩ := F.projective_nodes dim E
  exact node_count _ (t.ptEquiv' (e.toHom.seatOfEq pe.anchored)).injective.nontrivial x

lemma Family.nontrivial_nodes (dim : ∀ x, X.U.π.rdim x = 1)
    (E : F.Split) (e : Pass V F.a.J)
    {Y D : SchFT V.A} (r : Cart (Sp.map e.ψ) Y F.Z.U)
    (u : D ⟶ Y) (t : Cart (Sp.map e.ψ) D (nodes (X := F.Z.U) E F.regular))
    (ht : t.Comm r u (glue E F.regular)) (pe : e.Pointed)
    (nt : Nontrivial ↥(fiberZeros X.U (K.seat K.a) (X.j.hom.rawMap M.m.s) ∅))
    (x : F.a.J.Pt) :
    Nontrivial ((nodes (X := F.Z.U) E F.regular).pt (F.a.J.seat x)) :=
  F.nodes_at dim E e t pe (F.centralNodes E e r u t ht pe nt) x

end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.Family.nontrivial_nodes
