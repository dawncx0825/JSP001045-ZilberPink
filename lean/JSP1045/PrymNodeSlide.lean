import JSP1045.PrymNodeMap
import JSP1045.PrymSeparate

noncomputable section
namespace JSP1045.HallTile
open AlgebraicGeometry CategoryTheory Function Module SFT
open OAI.NumberTheory.Transcendence Groups Cell PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open BettiFrame BettiFrame.Family

variable {H : Hall} {I : Type} [Finite I] {n : Type} [Fintype n] [DecidableEq n]
    {P : SNC H.A} {z : I → (SFT.base (Sp H.A) ⟶ P.U)}
    {m : Marking H n (P.U.markCell z) 1}
    {d : Basis n H.A ((P.U.markCell z).HN 1)} {V : Panel 2 H n}

set_option maxHeartbeats 630000 in
theorem node_slide (frame : m.DefinesPeriodFrame d V)
    (inj : Injective H.a.toRingHom) (iz : Injective z)
    {D : SchFT H.A} [Smooth D.π] [IsProjective D.π]
    [DiscreteTopology (D.pt (H.seat (H.loc H.zero)))]
    (j : D ⟶ P.U) (r : I → (SFT.base (Sp H.A) ⟶ D)) (hr : ∀ i, r i ≫ j = z i) :
    ∃ (K : Hall) (e : Pass K H) (R : SNC K.A) (A : SchFT K.A) (b : A ⟶ R.U)
      (a : Cart (Sp.map e.ψ) R.U P.U) (c : Cart (Sp.map e.ψ) A D)
      (l : ℕ) (k : Marking K (Fin l) (Cell.pair b) 1)
      (d' : Basis (Fin l) K.A ((Cell.pair b).HN 1)) (M : Panel 2 K (Fin l))
      (p : M.Map (V.pull e)),
      e.Principal ∧ e.Pointed ∧ c.Comm a b j ∧
      k.Lattice ∧ k.DefinesPeriodFrame d' M ∧ M.Sound ∧ M.Integral ∧ M.BettiIntegral ∧ p.Epi := by
  obtain ⟨K,e,R,A,b,a,c,l,k,d',M,pr,pt,hb,lat,oth,snd,int,bet⟩ := local_node P j
  let y i := (Cart.base _).liftMap c (r i)
  have hy (i) : (Cart.base _).Comm c (y i) (r i) := Cart.comm_liftMap ..
  have hx (i) : (Cart.base _).Comm a (y i ≫ b) (z i) := by
    rw [← hr i]; exact (hy i).comp hb
  have iy : Injective ((markMap y).an (K.seat (K.loc K.zero))) := by
    rw [K.loc_zero]
    apply Prym.separate c pt hy inj
    intro i i' h
    exact iz (by rw [← hr i,← hr i',h])
  have E : (Sp.map e.ψ).pt (K.seat (K.loc K.zero)) = H.seat (H.loc H.zero) :=
    e.seatOfEq ((e.loc_lift K.zero).symm.trans (congrArg H.loc pt))
  have := (c.ptHomeo E).symm.discreteTopology
  obtain ⟨p,hp⟩ := framed_forget frame oth e a y hx iy
  exact ⟨K,e,R,A,b,a,c,l,k,d',M,p,pr,pt,hb,lat,oth,snd,int,bet,hp⟩

end JSP1045.HallTile
#print axioms JSP1045.HallTile.node_slide
