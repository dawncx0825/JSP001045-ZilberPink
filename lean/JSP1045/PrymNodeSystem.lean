import JSP1045.PrymNodeSlide


/-! From an actual marked smoothing to an integral panel surjecting
onto the given marked panel, on a pointed principal open of the
coefficient cover. -/
noncomputable section
namespace JSP1045.Prym.MarkedSmoothing
open AlgebraicGeometry CategoryTheory Function Module SFT
open OAI.NumberTheory.Transcendence Groups Cell PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open HallTile

variable {H : Hall} {I : Type} [Finite I] {n : Type} [Fintype n] [DecidableEq n]
    {P : SNC H.A} {z : I → (SFT.base (Sp H.A) ⟶ P.U)} {N : ℕ}
    {m : Marking H n (P.U.markCell z) 1}
    {d : Basis n H.A ((P.U.markCell z).HN 1)} {V : Panel 2 H n}

def NodeSystem (P : SNC H.A) {D : SchFT H.A} (j : D ⟶ P.U) (V : Panel 2 H n) : Prop :=
    ∃ (K : Hall) (e : Pass K H) (R : SNC K.A) (A : SchFT K.A) (b : A ⟶ R.U)
      (a : Cart (Sp.map e.ψ) R.U P.U) (c : Cart (Sp.map e.ψ) A D)
      (l : ℕ) (k : Marking K (Fin l) (Cell.pair b) 1)
      (d' : Basis (Fin l) K.A ((Cell.pair b).HN 1)) (M : Panel 2 K (Fin l))
      (p : M.Map (V.pull e)),
      e.Principal ∧ e.Pointed ∧ c.Comm a b j ∧
      k.Lattice ∧ k.DefinesPeriodFrame d' M ∧ M.Sound ∧ M.Integral ∧ M.BettiIntegral ∧ p.Epi

theorem of_marks (frame : m.DefinesPeriodFrame d V)
    (inj : Injective H.a.toRingHom) (iz : Injective z)
    {D : SchFT H.A} [Smooth D.π] [IsProjective D.π]
    [DiscreteTopology (D.pt (H.seat (H.loc H.zero)))]
    (j : D ⟶ P.U) (r : I → (SFT.base (Sp H.A) ⟶ D)) (hr : ∀ i, r i ≫ j = z i) :
    NodeSystem P j V :=
  node_slide frame inj iz j r hr

end JSP1045.Prym.MarkedSmoothing
#print axioms JSP1045.Prym.MarkedSmoothing.of_marks
