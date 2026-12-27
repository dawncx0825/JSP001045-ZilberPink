import JSP1045.PrymFlexibleSmooth

/-! Refine PrymInterior and PrymTowerStar by retaining the radial
property used to specialize to any prescribed subfamily. -/
noncomputable section
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients

variable {K J : Hall} {X : Scheme.{0}} {π : X ⟶ Sp K.A}
    {L : X.Line} {s h : X.Raw} (W : BranchSystem L s h π)

set_option maxHeartbeats 740000 in
theorem flexible_interior [IsProper π] [Smooth π] (b : Transverse π L s h) :
    ∃ (J : Hall) (u : Pass J K) (C : FreeBase (hallChart J) W.ι),
      u.Principal ∧ u.Pointed ∧ C.Flexible ∧ IsUnit (C.time^2-1) ∧ Nonempty (InteriorCover W u C) := by
  obtain ⟨J,u,op,pt,A,ha⟩ := FreeBase.free_poly_at K W.ι
  obtain ⟨B,l,hl,cx,ct,ck⟩ := A.restrict (A.t^2-1) (by intro j hj; simp [hj])
  have hb : B.Flexible := FreeBase.Flexible.inlet (B := A) (FreeBase.Flexible.poly ha) hl cx ct ck
  have ht : IsUnit (B.time^2-1) := by
    simpa only [FreeBase.time,ct,map_sub,map_one,map_pow] using hl.unit.map B.star.loc.ψ
  let r := B.x.ψ.comp u.ψ
  let T := pullback π (Sp.map r)
  let i : T ⟶ X := pullback.fst _ _
  let f : T ⟶ Sp B.Y.A := pullback.snd _ _
  have base : IsPullback i f π (Sp.map r) := .of_hasPullback _ _
  have : Smooth f := MorphismProperty.of_isPullback (P := @Smooth) base inferInstance
  have : IsProper f := MorphismProperty.of_isPullback (P := @IsProper) base inferInstance
  have : IsNoetherianRing B.Y.A := Algebra.FiniteType.isNoetherianRing J.E _
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨C,l,hc,cx,ct,_,sm⟩ :=
    B.smoothing_flex hb f (b.pull base) (fun k => (W.pull base).gen.reg k)
  refine ⟨J,u,C,op,pt,hc,B.clock_pull ht l ct,?_⟩
  let j := Sp.map (C.star.loc.ψ.comp l.ψ)
  let Y := pullback f j
  let q : Y ⟶ T := pullback.fst _ _
  let p : Y ⟶ Sp C.star.U.A := pullback.snd _ _
  have sq : IsPullback q p f j := .of_hasPullback _ _
  have pb : IsPullback (q ≫ i) p π (Sp.map ((C.star.loc.ψ.comp C.x.ψ).comp u.ψ)) := by
    have e : Sp.map ((C.star.loc.ψ.comp C.x.ψ).comp u.ψ) = j ≫ Sp.map r := by
      rw [cx]
      exact Sp.map_comp (C.star.loc.ψ.comp l.ψ) r
    rw [e]
    exact sq.paste_horiz base
  have eq := FreeBase.linear_identity W C u.ψ pb.w
  have gl : (q ≫ i).lineMap L = q.lineMap (i.lineMap L) := by simp
  have d : C.interior (i.rawMap s) (i.rawMap h) (W.pull base).w q p =
      C.interior s h W.w (q ≫ i) p := by
    simp only [FreeBase.interior,Scheme.Hom.comp_rawMap,RingHom.comp_apply]; rfl
  have e := sm Y q p sq
  rw [d,eq,← gl] at e
  obtain ⟨D,sd,pr,fin,fl,su,rk⟩ := e
  exact ⟨⟨Y,q ≫ i,p,pb,D,sd,pr,fin,fl,su,rk⟩⟩

end JSP1045.Prym
namespace JSP1045.Prym.NodeOrbit
open AlgebraicGeometry CategoryTheory Function SFT
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems

variable {K V : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} (F : Family (K := K) M)
    (e : Pass V F.a.J)

theorem flexible_star : ∃ A : Star F e, A.C.Flexible := by
  let r := F.liftBar e
  let Y := F.Z.bar.baseChange (Sp.map e.ψ)
  have : Smooth Y.π := MorphismProperty.of_isPullback (P := @Smooth) r.pb inferInstance
  have : IsProjective Y.π := IsProjective.of_isPullback r.pb inferInstance
  have : IsProper Y.π := IsProjective.isProper _
  have t := F.m.transverse.pull r.pb
  obtain ⟨W⟩ := t.linear
  obtain ⟨S,p,C,hp,pp,cp,tm,⟨cov⟩⟩ := flexible_interior (K := V) W t
  obtain ⟨o,h,z,_⟩ := C.reach 1 one_ne_zero
  obtain ⟨s,inj⟩ := S.dense_loc_injective.nonempty
  exact ⟨⟨W,S,p,pp,hp,C,tm,cov,o,h,z,s,inj⟩,cp⟩

end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.flexible_star
