import JSP1045.SliceInlet
import JSP1045.SliceStage

/-! A marked affine curve over a Hall chart, with the two fiber
properties tested at the lifted reference point. -/
noncomputable section
namespace JSP1045.BettiFrame.Family.Generic
open AlgebraicGeometry CategoryTheory Function SFT
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
variable {H K : Hall} {Y : SchFT H.A} {J : Type} [Finite J]

lemma right_inverse {e : Pass K H} {i : Stage H.A} (p : e.Inlet i.val)
    (τ : Localization.Away i.val →+* K.A) (h : τ.comp (loc i) = e.ψ) :
    ∃ r, r ≫ Sp.map τ = 𝟙 _ := by
  let := e.ψ.toAlgebra
  have := p.away
  have u := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away i.val) i.val
  let ρ := IsLocalization.Away.lift (S := K.A) i.val u
  have eq : ρ.comp e.ψ = loc i :=
    RingHom.ext fun x => IsLocalization.Away.lift_eq (S := K.A) i.val u x
  have e' : ρ.comp τ = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers i.val)
    change (ρ.comp τ).comp (loc i) = (RingHom.id _).comp (loc i)
    rw [RingHom.comp_assoc, h, eq, RingHom.id_comp]
  exact ⟨Sp.map ρ, by rw [← Sp.map_comp,e',Sp.map_id]⟩

set_option maxHeartbeats 850000 in
theorem chart_curve [GeometricPeriods.Tin]
    (y : J → (base (Sp H.A) ⟶ Y)) (fp : IsFP Y.π)
    (s : H.Mark) (σ : FractionRing H.A →+* ℂ)
    (h : σ.comp (into H.A) = (H.loc s).toRingHom)
    [Smooth (Y.baseChange (Sp.map (into H.A))).π]
    [IsQuasiProjective (Y.baseChange (Sp.map (into H.A))).π]
    [PathConnectedSpace ((Y.baseChange (Sp.map (into H.A))).pt (Sp.pt σ))] :
    ∃ (K : Hall) (e : Pass K H) (P : SNC K.A) (T : SchFT K.A)
      (c : Cart (Sp.map e.ψ) T Y) (x : J → (base (Sp K.A) ⟶ P.U)) (b : P.U ⟶ T),
      e.Principal ∧ e.lift K.zero = s ∧
      IsAffineHom P.U.π ∧ (∀ t, P.U.π.rdim t = 1) ∧ Injective x ∧
      (∀ j, (Cart.base _).Comm c (x j ≫ b) (y j)) ∧ SliceFiber (K.seat (K.loc K.zero)) b := by
  have : CharZero H.A := H.a.toRingHom.charZero
  obtain ⟨i,P,g,z,aff,dim,inj,hz,fib⟩ := stage y fp σ
  obtain ⟨K,e,τ,p,l,tc,pt⟩ := choose_open h i
  obtain ⟨r,hr⟩ := right_inverse p τ tc
  let v := Sp.map τ
  let t := Sp.map (loc i)
  have eq : v ≫ t = Sp.map e.ψ := (Sp.map_comp ..).symm.trans (congrArg Sp.map tc)
  let a := P.U.cart v
  let d := (Y.baseChange t).cart v
  let x j := (Cart.base v).liftMap a (z j)
  have hx (j) : (Cart.base v).Comm a (x j) (z j) := Cart.comm_liftMap ..
  refine ⟨K,e,P.baseChange v,_,(d.comp (Y.cart t)).cast eq,x,g.baseChange v,
    ⟨_,p⟩,l,MorphismProperty.of_isPullback (P := @IsAffineHom) a.pb aff,
    fun w => (Scheme.Hom.rdim_baseChange a.pb w).trans (dim _),?_,?_,
    (fiber_change pt (comm_baseChange g v)).mpr fib⟩
  · intro j k he
    apply inj
    apply SFT.Hom.ext
    have e1 := (hx j).eq
    rw [he,(hx k).eq] at e1
    have e2 := congrArg (fun m => r ≫ m) e1
    change r ≫ Sp.map τ ≫ (z k).hom = r ≫ Sp.map τ ≫ (z j).hom at e2
    simpa only [← Category.assoc,hr,Category.id_comp] using e2.symm
  · intro j
    have hy : (Cart.base t).Comm (Y.cart t) (z j ≫ g) (y j) := by
      rw [hz]; exact Cart.comm_liftMap ..
    have hm := (hx j).comp (comm_baseChange g v)
    unfold Cart.Comm
    change (x j ≫ g.baseChange v).hom ≫ d.hom ≫ (Y.cart t).hom = Sp.map e.ψ ≫ (y j).hom
    rw [← Category.assoc,hm.eq,Category.assoc,hy.eq,← eq,Category.assoc]
    rfl

end JSP1045.BettiFrame.Family.Generic
#print axioms JSP1045.BettiFrame.Family.Generic.chart_curve
