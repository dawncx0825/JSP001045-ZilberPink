import JSP1045.PrymNodeStiff
import JSP1045.PrymNodeEpi

/-! An actual marked integral system on a large open of the moving
family, with scalar monodromy centralizer at every mark and an
epimorphism on a principal open of the original central section. -/
noncomputable section
set_option maxHeartbeats 160000
namespace JSP1045.Prym.NodeOrbit
open AlgebraicGeometry CategoryTheory Function Module SFT
open OAI.NumberTheory.Transcendence Groups Cell PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open HallTile BettiFrame BettiFrame.Family Central

variable {K : Hall} {I : Type} {X : SNC K.A}
    {z : I → (SFT.base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} {n : Type} [Fintype n] [DecidableEq n]
    {W : Panel 2 K n}

def Realization (F : Family (K := K) M) (W : Panel 2 K n) : Prop :=
  ∃ (Q : F.Split) (V : Hall) (e : Pass V F.a.J)
    (Y : SNC V.A) (D : SchFT V.A) (u : D ⟶ Y.U)
    (r : Cart (Sp.map e.ψ) Y.U F.Z.U)
    (t : Cart (Sp.map e.ψ) D (nodes (X := F.Z.U) Q F.regular))
    (l : ℕ) (P : Panel 2 V (Fin l))
    (k : Marking V (Fin l) (Cell.pair u) 1)
    (d : Basis (Fin l) V.A ((Cell.pair u).HN 1))
    (H : Hall) (g : Pass H V) (p : (P.pull g).Map (W.pull (F.a.proj.comp (e.comp g)))),
    e.Pointed ∧ e.Principal ∧ t.Comm r u (glue Q F.regular) ∧
    k.Lattice ∧ k.DefinesPeriodFrame d P ∧ P.Sound ∧ P.Integral ∧ P.BettiIntegral ∧
    (∀ s : V.Mark, Scalars ℚ_[2] (sailAction P.toArithmeticSystem s)) ∧
    g.Pointed ∧ (F.a.proj.comp (e.comp g)).Principal ∧
    (∀ i, (e.comp g).ψ (F.a.coord i) = 0) ∧ p.Epi

end JSP1045.Prym.NodeOrbit
