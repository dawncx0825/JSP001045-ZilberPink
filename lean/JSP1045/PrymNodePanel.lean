import JSP1045.PrymNodeData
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

variable [Finite I] [Nontrivial I]
    {m : Marking K n (X.U.markCell z) 1} {d : Basis n K.A ((X.U.markCell z).HN 1)}

theorem Family.realize (F : Family (K := K) M) (inj : Injective K.a.toRingHom)
    (dim : ∀ x, X.U.π.rdim x = 1) (iz : Injective z)
    [PathConnectedSpace (X.U.pt (K.seat K.a))] (fr : m.DefinesPeriodFrame d W) :
    Realization F W := by
  obtain ⟨Q⟩ := F.split
  obtain ⟨et,pr⟩ := F.projective_nodes dim Q
  obtain ⟨V,e,Y,D,u,r,t,l,k,d',P,he,pe,ht,lat,frame,sound,int,bet⟩ :=
    local_node F.Z (glue (X := F.Z.U) Q F.regular)
  obtain ⟨et',pr',cl,sep⟩ := F.pull_geometry dim Q e r u t ht
  obtain ⟨nt,H,g,map,pg,hp,zr,epi⟩ := F.special_epi e r Q t ht he pe inj iz fr frame
  have := IsProjective.isProper D.π
  obtain ⟨pair,single⟩ := stiff_node V Y u
  have sc := F.scalars e r Q u t ht he pe pair single (a := k) (A := P.toArithmeticSystem)
    frame.toDefinesRail.toDefinesArithmeticTransport
  exact ⟨Q,V,e,Y,D,u,r,t,l,P,k,d',H,g,map,pe,he,ht,lat,frame,sound,int,bet,sc,pg,hp,zr,epi⟩

end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.Family.realize
