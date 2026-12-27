import JSP1045.SliceFrame
import JSP1045.SlicePeriod
import JSP1045.SliceConnected
import JSP1045.SliceDescend

/-! The original period matrix has moderate growth on a principal
restriction, proved using only the marked affine curve. -/
noncomputable section
namespace JSP1045.HallTile
open AlgebraicGeometry CategoryTheory Function Module SFT
open OAI.NumberTheory.Transcendence Groups Cell PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink.Coefficients
open BettiFrame BettiFrame.Family

variable {H K : Hall} {P : SNC H.A} {y : Option (Fin 1) → (SFT.base (Sp H.A) ⟶ P.U)}
    {n : Type} [Fintype n] [DecidableEq n]
    {m : Marking H n (P.U.markCell y) 1}
    {d : Basis n H.A ((P.U.markCell y).HN 1)} {V : Panel 2 H n}

set_option maxHeartbeats 920000 in
theorem CurveAt.growth {v : Pass K H} (h : CurveAt P y v) (pv : v.Principal)
    (frame : m.DefinesPeriodFrame d V) :
    ∃ (J : Hall) (u : Pass J H), u.Principal ∧ Moderate (V.pull u).P := by
  obtain ⟨Q,T,c,z,b,aff,dim,iz,comm,fib⟩ := h
  obtain ⟨J,e,R,x,a,l,k,d',M,pe,et,cx,lat,fr,snd,int,bet⟩ := local_panel Q z
  let p := T.cart (Sp.map e.ψ)
  let g := a.liftMap p b
  have hg : a.Comm p g b := Cart.comm_liftMap ..
  have eq : Sp.map e.ψ ≫ Sp.map v.ψ = Sp.map (v.comp e).ψ := (Sp.map_comp ..).symm
  let r := (p.comp c).cast eq
  have hw (i) : (Cart.base _).Comm r (x i ≫ g) (y i) :=
    comm_chain eq ((cx i).comp hg) (comm i)
  have E : (Sp.map e.ψ).pt (J.seat (J.loc J.zero)) = K.seat (K.loc K.zero) :=
    e.seatOfEq ((e.loc_lift J.zero).symm.trans (congrArg K.loc et))
  have rf := (fiber_change E hg).mpr fib
  have ra := MorphismProperty.of_isPullback (P := @IsAffineHom) a.pb aff
  have prop : FiberPropagation := fun _ A => snc_connected A
  refine ⟨J,v.comp e,pv.comp pe,?_⟩
  intro S _ _ _ v' hv sv B hB
  exact growth_pulled prop frame (v.comp e) R x _ r g hw ra rf fr snd bet none v' hv sv B hB

end JSP1045.HallTile
#print axioms JSP1045.HallTile.CurveAt.growth
