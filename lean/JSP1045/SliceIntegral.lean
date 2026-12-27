import JSP1045.SliceBoundary
import JSP1045.SliceDescend

/-! The only realization input needed for the slice is the degeneration
of an affine curve with two distinct sections. -/
noncomputable section
namespace JSP1045.HallTile
open AlgebraicGeometry CategoryTheory Function Module SFT
open OAI.NumberTheory.Transcendence Groups Cell PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open BettiFrame BettiFrame.Family
variable {H J K L : Hall} {P : SNC H.A}
    {y : Option (Fin 1) → (SFT.base (Sp H.A) ⟶ P.U)}

def CurveBoundaryTest : Prop :=
  ∀ (K : Hall) (Q : SNC K.A) (z : Option (Fin 1) → (SFT.base (Sp K.A) ⟶ Q.U)),
    Injective K.a.toRingHom → IsAffineHom Q.U.π → (∀ t, Q.U.π.rdim t = 1) → Injective z →
      PathConnectedSpace (Q.U.pt (K.seat (K.loc K.zero))) → Degenerates Q z

set_option maxHeartbeats 980000 in
theorem CurveAt.to_slice {v : Pass K H} (h : CurveAt P y v) (inj : Injective K.a.toRingHom)
    (test : CurveBoundaryTest) :
    ∃ (J : Hall) (e : Pass J K), DenseFinite e ∧ SliceAt (P.U.markCell y) (v.comp e) := by
  obtain ⟨Q,T,c,z,b,aff,dim,iz,comm,fib⟩ := h
  obtain ⟨J,e,t,R,x,a,l,k,d,M,de,et,cx,frame,src⟩ :=
    (test K Q z inj aff dim iz fib.1).realized inj
  let p := T.cart (Sp.map e.ψ)
  let g := a.liftMap p b
  let w i := x i ≫ g
  have hg : a.Comm p g b := Cart.comm_liftMap ..
  have eq : Sp.map e.ψ ≫ Sp.map v.ψ = Sp.map (v.comp e).ψ := (Sp.map_comp ..).symm
  let r := (p.comp c).cast eq
  have hw (i) : (Cart.base _).Comm r (w i) (y i) :=
    comm_chain eq ((cx i).comp hg) (comm i)
  obtain ⟨j,hj⟩ := markMap_square_cart _ r hw
  have E : (Sp.map e.ψ).pt (J.seat (J.loc t)) = K.seat (K.loc K.zero) :=
    e.seatOfEq (et.trans K.loc_zero.symm)
  obtain ⟨pc,inj'⟩ := (fiber_change E hg).mpr fib
  exact ⟨J,e,de,_,R.U,w,x,Along.pairCart _ _ _ _ hj,g,t,l,k,d,M,
    Along.isCart_pairCart hj,fun _ => rfl,pc,inj',frame,src⟩

end JSP1045.HallTile
#print axioms JSP1045.HallTile.CurveAt.to_slice
