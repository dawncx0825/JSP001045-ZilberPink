import JSP1045.PrymNodeMotion

/-! The moving-node monodromy has scalar centralizer at every mark,
in particular the generic marks used for arithmetic comparison. -/
noncomputable section
set_option maxHeartbeats 320000
namespace JSP1045.Prym.NodeOrbit
open AlgebraicGeometry CategoryTheory Set SFT
open OAI.NumberTheory.Transcendence Betti Analytic Cell
open PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies Central

variable {K V : Hall} {n : Type} [Fintype n] [DecidableEq n] {A : ArithmeticSystem 2 V n}

theorem change_mark {s : V.Mark} (h : Scalars ℚ_[2] (sailAction A s)) (t : V.Mark) :
    Scalars ℚ_[2] (sailAction A t) := by
  let i := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath t s)
  let j := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath s t)
  apply h.transport (fun q => ((i.map V.loc).trans q).trans (j.map V.loc))
    (LinearEquiv.refl ℚ_[2] _)
  intro q v
  have eq : A.tr t t (V.sail (((i.map V.loc).trans q).trans (j.map V.loc))) =
      A.tr s s (V.sail q) := by
    rw [V.sail_trans,V.sail_trans,A.tr_trans t s t,A.tr_trans t s s,A.tr_sail,A.tr_sail,
      one_mul,mul_one]
  change (A.tr s s (V.sail q)).val.mulVecLin v = (A.tr t t _).val.mulVecLin v
  rw [eq]

namespace Family

variable {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} (F : Family (K := K) M)
    (e : Pass V F.a.J) {Y D : SchFT V.A} (r : Cart (Sp.map e.ψ) Y F.Z.U)

theorem scalars (Q : F.Split) (u : D ⟶ Y) [IsPreimmersion u.hom]
    (t : Cart (Sp.map e.ψ) D (nodes (X := F.Z.U) Q F.regular))
    (ht : t.Comm r u (glue Q F.regular)) (he : e.Principal) (pe : e.Pointed)
    [PathConnectedSpace (X.U.pt (K.seat K.a))] [Nontrivial (D.pt (V.seat V.a))]
    [Etale D.π] [IsProper D.π] [Scheme.IsSeparated D.X]
    (h : (Cell.pair u).Stiff (anOver _) V.seat) (m : (single Y).Stiff (anOver _) V.seat)
    {a : Marking V n (Cell.pair u) 1} (frame : a.DefinesArithmeticTransport A) (s : V.Mark) :
    Scalars ℚ_[2] (sailAction A s) := by
  have sweeps := F.sweeps e r Q u t ht he pe
  have hg := (F.a.proj_pt.comp pe).anchored
  have g := (F.a.proj.comp e).toHom.seatOfEq hg
  have : PathConnectedSpace (Y.pt (V.seat V.a)) :=
    ((F.ambient e r).pb.anHomeomorph g).symm.surjective.pathConnectedSpace
      ((F.ambient e r).pb.anHomeomorph g).symm.continuous
  have : PathConnectedSpace (Y.pt (V.seat (V.loc V.zero))) := by
    rw [V.loc_zero];infer_instance
  apply change_mark (s := V.zero) _ s
  refine Sweeps.adic (d := F.ambient e r) ?_ h m frame
  rw [V.loc_zero]
  exact sweeps

end Family
end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.change_mark
#print axioms JSP1045.Prym.NodeOrbit.Family.scalars
