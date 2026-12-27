import JSP1045.PrymTowerPanel
import JSP1045.PrymTowerLanding

/-! The original marked system and the small family are retained when
adding the two variables that free the boundary nodes. -/
noncomputable section
set_option maxHeartbeats 540000
namespace JSP1045.Prym.NodeOrbit
open AlgebraicGeometry CategoryTheory Function Module SFT
open OAI.NumberTheory.Transcendence Groups Cell PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open HallTile BettiFrame BettiFrame.Family Central

variable {K : Hall} {I : Type} {X : SNC K.A}
    {z : I → (SFT.base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {n : Type} [Fintype n] [DecidableEq n] {W : Panel 2 K n}
    [Finite I] [Nontrivial I]
    {m : Marking K n (X.U.markCell z) 1} {d : Basis n K.A ((X.U.markCell z).HN 1)}

theorem Universal.expansion (U : Universal X z N W)
    (fr : m.DefinesPeriodFrame d W) (inj : Injective K.a.toRingHom)
    (dim : ∀ x, X.U.π.rdim x = 1) (iz : Injective z)
    (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero)))) (high : 2 < N) :
    ∃ (A : Moving (completed U.F.Z) (unmarked (completed U.F.Z)) N
        (Sp.pt U.F.a.J.a.toRingHom))
      (F : Family (K := U.F.a.J) A), A.m = forgetMarks U.F.m ∧ Mobile F := by
  obtain ⟨Q,V,e,Y,D,u,r,t,l,P,k,d',H,g,p,pe,he,ht,_,frame,_⟩ := U.R
  obtain ⟨a,b,base⟩ := pull_marked fr U.g U.a.U U.marks
  have hd (x) := (Scheme.Hom.rdim_baseChange U.a.U.pb x).trans (dim _)
  have iw : Injective U.w := by
    have h := separate U.a.U U.pg U.marks inj iz
    intro i j e
    apply (markPt (U.B.seat U.B.a) I).injective
    apply h
    change (markMap U.w).pt _ = (markMap U.w).pt _
    rw [markMap_pt,markMap_pt,e]
  obtain ⟨et,pr,cl,sep⟩ := U.F.pull_geometry hd Q e r u t ht
  have nt := (U.F.special_epi e r Q t ht he pe U.inj iw base frame).1
  have zeros := U.F.centralRoots Q e r u t ht pe nt
  rw [K.loc_zero] at pc
  let j := U.a.U.ptHomeo (U.g.toHom.seatOfEq U.pg.anchored)
  have : PathConnectedSpace (U.Z.U.pt (U.B.seat U.B.a)) :=
    j.symm.surjective.pathConnectedSpace j.symm.continuous
  let b := U.F.b.U.ptHomeo (U.F.a.proj.toHom.seatOfEq U.F.a.proj_pt.anchored)
  have : PathConnectedSpace (U.F.Z.U.pt (U.F.a.J.seat U.F.a.J.a)) :=
    b.symm.surjective.pathConnectedSpace b.symm.continuous
  exact expand_nodes U.F.m (fun x =>
    (Scheme.Hom.rdim_baseChange U.F.b.U.pb x).trans (hd _))
    (high.trans_le U.F.m.high) zeros

end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.Universal.expansion
