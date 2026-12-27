import JSP1045.PrymStarSmoothing
import JSP1045.PrymScopeCompact
import JSP1045.PrymTowerRay

/-! Connecting the completed moving system with the compact test.
The reanchoring does not change the schemes, nor the punctured
parameter chart, nor the Betti fibers over its ordinary face. -/
noncomputable section
set_option maxHeartbeats 420000
namespace JSP1045.Prym.NodeOrbit.Star
open AlgebraicGeometry CategoryTheory Function SFT
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open MarkedSmoothing

variable {K V : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    {e : Pass V F.a.J} (A : Star F e) (he : e.Principal)

abbrev faceMap : C(A.S.Pt,(Sp V.A).pt ℂ) := V.seat.comp A.p.pt

lemma faceMap_apply (x : A.S.Pt) :
    (A.smoothing he).pointBase ((A.smoothing he).C.Y.H.seat (A.o.pt x)) = A.faceMap x := by
  change (Sp.map (A.C.x.ψ.comp A.p.ψ)).pt (A.C.Y.H.seat (A.o.pt x)) =
    V.seat (A.p.pt x)
  have h : A.C.x.pt (A.o.pt x) = x :=
    congrArg (fun f : Hom A.S A.S => f.pt x) A.retract
  rw [Sp.map_comp,Scheme.pt.pt_comp,A.C.x.seat,h]
  exact A.p.toHom.seat _

lemma faceMap_eq (x : A.S.Pt) :
    Scheme.Hom.pt (𝟙 (Sp V.A)) (A.faceMap x) = V.seat (A.p.pt x) := Scheme.pt.pt_id _

lemma face_conn (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero)))) :
    PathConnectedSpace (F.Z.U.pt (A.genericGround.seat
      (A.genericGround.loc A.genericGround.zero))) := by
  rw [Hall.loc_zero]
  let c := F.b.U.ptHomeo (F.a.proj.toHom.seat (e.pt A.genericBase))
  have := HallTile.snc_connected X pc (F.a.proj.pt (e.pt A.genericBase))
  exact c.symm.surjective.pathConnectedSpace c.symm.continuous

lemma face_dim (dim : ∀ x, X.U.π.rdim x = 1) (x) : F.Z.U.π.rdim x = 1 :=
  (Scheme.Hom.rdim_baseChange F.b.U.pb x).trans (dim _)

lemma face_all (all : Set.range X.j.hom = Set.univ) : Set.range F.Z.j.hom = Set.univ := by
  rw [SnPair.range_pullback F.b.comm.pb,all,Set.preimage_univ]

end JSP1045.Prym.NodeOrbit.Star
#print axioms JSP1045.Prym.NodeOrbit.Star.face_conn
#print axioms JSP1045.Prym.NodeOrbit.Star.faceMap_apply
