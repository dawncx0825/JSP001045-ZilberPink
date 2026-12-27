import JSP1045.PrymNodePanel

/-! Starting from a framed marked curve, choose a dense generically
finite refinement, construct the moving-node family there, and retain
the actual principal restriction and quotient map. -/
noncomputable section
set_option maxHeartbeats 450000
namespace JSP1045.Prym.NodeOrbit
open AlgebraicGeometry CategoryTheory Function Module SFT
open OAI.NumberTheory.Transcendence Groups Cell PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open HallTile BettiFrame BettiFrame.Family Central

variable {K : Hall} {I : Type} {X : SNC K.A}
    {z : I → (SFT.base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {n : Type} [Fintype n] [DecidableEq n] {W : Panel 2 K n}

structure Universal (X : SNC K.A) (z : I → (SFT.base (Sp K.A) ⟶ X.U)) (N : ℕ)
    (W : Panel 2 K n) where
  B : Hall
  g : Pass B K
  dg : DenseFinite g
  pg : g.Pointed
  inj : Injective B.a.toRingHom
  Z : SNC B.A
  w : I → (SFT.base (Sp B.A) ⟶ Z.U)
  a : SnPair.Cart (Sp.map g.ψ) Z X
  marks : ∀ i, (Cart.base _).Comm a.U (w i) (z i)
  M : Moving Z w N (Sp.pt B.a.toRingHom)
  F : Family (K := B) M
  R : Realization F (W.pull g)

variable [Finite I] [Nontrivial I]
    {m : Marking K n (X.U.markCell z) 1} {d : Basis n K.A ((X.U.markCell z).HN 1)}

theorem universal (fr : m.DefinesPeriodFrame d W) (inj : Injective K.a.toRingHom)
    (dim : ∀ x, X.U.π.rdim x = 1) (iz : Injective z)
    (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero)))) (N : ℕ) :
    Nonempty (Universal X z N W) := by
  obtain ⟨B,g,Z,w,a,dg,pg,ib,marks,⟨M⟩⟩ := hall_moving X z inj dim N
  have pt : g.Pointed := pg
  obtain ⟨u,f,hf⟩ := pull_marked fr g a.U marks
  have hd (x) := (Scheme.Hom.rdim_baseChange a.U.pb x).trans (dim _)
  have iw : Injective w := by
    have h := separate a.U pt marks inj iz
    intro i i' e
    apply (markPt (B.seat B.a) I).injective
    apply h
    change (markMap w).pt _ = (markMap w).pt _
    rw [markMap_pt,markMap_pt,e]
  rw [K.loc_zero] at pc
  let j := a.U.ptHomeo (g.toHom.seatOfEq pt.anchored)
  have : PathConnectedSpace (Z.U.pt (B.seat B.a)) :=
    j.symm.surjective.pathConnectedSpace j.symm.continuous
  obtain ⟨F⟩ := M.family
  have R := F.realize ib hd iw hf
  exact ⟨⟨B,g,dg,pt,ib,Z,w,a,marks,M,F,R⟩⟩

end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.universal
