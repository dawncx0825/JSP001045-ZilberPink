import JSP1045.PrymDescent
import JSP1045.PrymNodeSource

/-! Pass to the chart carrying the actual period basis before smoothing. -/
noncomputable section
namespace JSP1045.HallTile
open AlgebraicGeometry CategoryTheory Function Module SFT
open OAI.NumberTheory.Transcendence Groups Cell PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink.Coefficients
open BettiFrame BettiFrame.Family

attribute [local instance high] RemainingTests._proof_1

private lemma anchor_inj {K J : Hall} {e : Pass J K} (pe : e.Principal) (pt : e.Pointed)
    (inj : Injective K.a.toRingHom) : Injective J.a.toRingHom := by
  obtain ⟨r,p⟩ := pe
  let := e.ψ.toAlgebra
  have := p.away
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  obtain ⟨n,b,hb⟩ := IsLocalization.Away.surj r y
  have e : K.a b = 0 := by
    have j := DFunLike.congr_fun pt.anchored b
    rw [← j]
    change J.a.toRingHom (algebraMap K.A J.A b) = 0
    rw [← hb,map_mul,hy,zero_mul]
  have h : b = 0 := inj (e.trans (map_zero _).symm)
  rw [h,map_zero] at hb
  exact (mul_eq_zero.mp hb).resolve_right (p.unit.pow n).ne_zero

set_option maxHeartbeats 700000 in
theorem choose_frame {I : Type} [Finite I] {K : Hall}
    (Q : SNC K.A) (z : I → (SFT.base (Sp K.A) ⟶ Q.U))
    (inj : Injective K.a.toRingHom) (aff : IsAffineHom Q.U.π) (dim : ∀ t, Q.U.π.rdim t = 1)
    (iz : Injective z) (pc : PathConnectedSpace (Q.U.pt (K.seat (K.loc K.zero)))) (i : I) :
    ∃ (J : Hall) (e : Pass J K) (R : SNC J.A) (x : I → (SFT.base (Sp J.A) ⟶ R.U))
      (a : Cart (Sp.map e.ψ) R.U Q.U) (l : ℕ) (k : Marking J (Fin l) (R.U.markCell x) 1)
      (d' : Basis (Fin l) J.A ((R.U.markCell x).HN 1)) (M : Panel 2 J (Fin l)),
      DenseFinite e ∧ e.lift J.zero = K.zero ∧ (∀ i, (Cart.base _).Comm a (x i) (z i)) ∧
      k.DefinesPeriodFrame d' M ∧ k.Lattice ∧ M.Sound ∧ M.Integral ∧ M.BettiIntegral ∧
      Moderate M.P ∧ Injective J.a.toRingHom ∧ IsAffineHom R.U.π ∧ (∀ t, R.U.π.rdim t = 1) ∧
      Injective x ∧ PathConnectedSpace (R.U.pt (J.seat (J.loc J.zero))) := by
  obtain ⟨J,e,R,x,a,l,k,d',M,pe,et,cx,lat,fr,snd,int,bet⟩ := local_panel Q z
  have E : (Sp.map e.ψ).pt (J.seat (J.loc J.zero)) = K.seat (K.loc K.zero) :=
    e.seatOfEq ((e.loc_lift J.zero).symm.trans (congrArg K.loc et))
  let w := a.ptHomeo E
  have pc' : PathConnectedSpace (R.U.pt (J.seat (J.loc J.zero))) :=
    w.symm.surjective.pathConnectedSpace w.symm.continuous
  have ra := MorphismProperty.of_isPullback (P := @IsAffineHom) a.pb aff
  have prop : FiberPropagation := fun _ A => snc_connected A
  have gr : Moderate M.P := affine_frame (H := J) (P := R) (y := x) (m := k)
    (d := d') (V := M) prop ra pc' fr snd bet i
  refine ⟨J,e,R,x,a,l,k,d',M,DenseFinite.principal pe,et,cx,fr,lat,snd,int,bet,gr,
    anchor_inj pe et inj,ra,fun t => (Scheme.Hom.rdim_baseChange a.pb t).trans (dim _),?_,pc'⟩
  intro j j' h
  have sep := Prym.separate a (g := e) et cx inj iz
  apply (markPt (J.seat J.a) I).injective
  apply sep
  change (markMap x).pt _ = (markMap x).pt _
  rw [markMap_pt,markMap_pt,h]

end JSP1045.HallTile
#print axioms JSP1045.HallTile.choose_frame
