import OAI.NumberTheory.Transcendence.Geo.An.SNCDense
import JSP1045.PrymTowerAnchor
import JSP1045.PrymTowerCompact

/-! An expansion preserving the central family as a pointed section.
At the larger level all nodes are mobile. In particular the matrix
centralizer for the compact relative H¹ is scalar at every mark. -/
noncomputable section
set_option maxHeartbeats 380000
namespace JSP1045.Prym.NodeOrbit
open AlgebraicGeometry CategoryTheory Module SFT
open OAI.NumberTheory.Transcendence Cell PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open HallTile Central

variable {K V : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)}

def Mobile (F : Family (K := K) M) : Prop :=
  ∃ (Q : F.Split) (J : Hall) (f : Pass J F.a.J)
    (Y : SNC J.A) (D : SchFT J.A) (u : D ⟶ Y.U)
    (r : Cart (Sp.map f.ψ) Y.U F.Z.U)
    (t : Cart (Sp.map f.ψ) D (nodes (X := F.Z.U) Q F.regular))
    (l : ℕ) (P : Panel 2 J (Fin l))
    (k : Marking J (Fin l) (Cell.pair u) 1)
    (d : Basis (Fin l) J.A ((Cell.pair u).HN 1)),
    f.Pointed ∧ f.Principal ∧ t.Comm r u (glue Q F.regular) ∧
    k.Lattice ∧ k.DefinesPeriodFrame d P ∧ P.Sound ∧ P.Integral ∧ P.BettiIntegral ∧
    (∀ s : J.Mark, Scalars ℚ_[2] (sailAction P.toArithmeticSystem s))

lemma Family.mobile (F : Family (K := K) M) (dim : ∀ x, X.U.π.rdim x = 1)
    [PathConnectedSpace (X.U.pt (K.seat K.a))]
    (nt : Nontrivial ↥(fiberZeros X.U (K.seat K.a) (X.j.hom.rawMap M.m.s) ∅)) :
    Mobile F := by
  obtain ⟨Q⟩ := F.split
  obtain ⟨et,pr⟩ := F.projective_nodes dim Q
  obtain ⟨J,e,Y,D,u,r,t,l,k,d,P,he,pe,ht,lat,frame,sound,int,bet⟩ :=
    local_node F.Z (glue (X := F.Z.U) Q F.regular)
  obtain ⟨et',pr',cl,sep⟩ := F.pull_geometry dim Q e r u t ht
  have := F.centralNodes Q e r u t ht pe nt
  have := IsProjective.isProper D.π
  obtain ⟨pair,single⟩ := stiff_node J Y u
  have sc := F.scalars e r Q u t ht he pe pair single (a := k) (A := P.toArithmeticSystem)
    frame.toDefinesRail.toDefinesArithmeticTransport
  exact ⟨Q,J,e,Y,D,u,r,t,l,P,k,d,pe,he,ht,lat,frame,sound,int,bet,sc⟩

theorem expand_nodes (m : MarkedPolynomial X z N) (dim : ∀ x, X.U.π.rdim x = 1)
    (high : 2 < m.n) [PathConnectedSpace (X.U.pt (K.seat K.a))]
    (nt : Nontrivial ↥(fiberZeros X.bar (K.seat K.a) m.s ∅)) :
    ∃ (A : Moving (completed X) (unmarked (completed X)) N (Sp.pt K.a.toRingHom))
      (F : Family (K := K) A), A.m = forgetMarks m ∧ Mobile F := by
  obtain ⟨A,eq⟩ := movable_compact m dim high
  obtain ⟨F⟩ := A.family
  have pc := SFT.pathConnectedSpace_pt_of_snc X.snc X.j
    (fun x => (X.range x).mpr) (K.seat K.a)
  letI : PathConnectedSpace ((completed X).U.pt (K.seat K.a)) := pc
  refine ⟨A,F,eq,F.mobile (compact_dim X dim) ?_⟩
  rw [eq]
  change Nontrivial ↥(fiberZeros X.bar _ ((𝟙 X.bar.X : X.bar.X ⟶ X.bar.X).rawMap m.s) ∅)
  rw [Scheme.Hom.id_rawMap,RingHom.id_apply]
  exact nt

end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.expand_nodes
