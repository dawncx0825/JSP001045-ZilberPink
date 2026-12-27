import JSP1045.SliceDominating
import JSP1045.SliceDominated
import JSP1045.SliceGrowth

/-! Formulate the geometric input for a curve in arbitrary frames.
An adapted basis can be chosen after a further finite cover. -/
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

set_option maxHeartbeats 1050000 in
theorem CurveAt.inside {v : Pass K H} (h : CurveAt P y v)
    (frame : m.DefinesPeriodFrame d V) (inj : Injective K.a.toRingHom)
    (test : CurveEmbedding) : InBoundary (V.pull v) := by
  let := inputMixed
  let := inputLog
  let := MarkArtin.laws
  let := MarkArtin.maps
  let := @MetricVelocity.of_prerequisites MarkArtin.kit
  obtain ⟨Q,T,c,z,b,aff,dim,iz,comm,fib⟩ := h
  obtain ⟨J,e,R,x,a,l,k,d',M,pe,et,cx,fr,hm⟩ := curve_dominating test Q z inj aff dim iz fib.1 none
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
  have pc := rf.1
  obtain ⟨j,hj⟩ := markMap_square_cart _ r hw
  obtain ⟨q,mono⟩ := slice_after_pull (compatible P y) frame fr (v.comp e)
    (Along.isCart_pairCart hj) g (fun _ => rfl) J.zero rf.2
  have ex : ∃ u : ((V.pull v).pull e).Map M, u.Mono := by
    rw [← Panel.pull_comp]
    exact ⟨q,mono⟩
  obtain ⟨u,hu⟩ := ex
  exact hm.sub (DenseFinite.principal pe) u hu

end JSP1045.HallTile
#print axioms JSP1045.HallTile.CurveAt.inside
