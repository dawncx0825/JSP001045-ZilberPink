import JSP1045.PrymPencil

/-! Realize the smoothing and the Legendre parameter over the same
punctured affine chart, with the branch moving in the full linear system. -/
noncomputable section
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients

variable {K J : Hall} {X : Scheme.{0}} {π : X ⟶ Sp K.A}
    {L : X.Line} {s h : X.Raw} (W : BranchSystem L s h π)

structure InteriorCover (u : Pass J K) (C : FreeBase (hallChart J) W.ι) where
  Y : Scheme.{0}
  q : Y ⟶ X
  p : Y ⟶ Sp C.star.U.A
  pb : IsPullback q p π (Sp.map ((C.star.loc.ψ.comp C.x.ψ).comp u.ψ))
  D : DoubleCover (q.lineMap L)
    (p.linCombo (C.star.loc.ψ ∘ C.branch (u.ψ ∘ W.c) (u.ψ ∘ W.a)) (fun i => q.rawMap (W.w i)))
  smooth : Smooth (D.p ≫ p)
  proper : IsProper (D.p ≫ p)
  finite : IsFinite D.p
  flat : Flat D.p
  surjective : Surjective D.p
  degree : ∀ y, D.p.finrank y = 2

set_option maxHeartbeats 740000 in
theorem common_interior [IsProper π] [Smooth π] (b : Transverse π L s h) :
    ∃ (J : Hall) (u : Pass J K) (C : FreeBase (hallChart J) W.ι),
      u.Principal ∧ u.Pointed ∧ IsUnit (C.time^2-1) ∧ Nonempty (InteriorCover W u C) := by
  obtain ⟨J,u,op,pt,⟨A⟩⟩ := free_at K W.ι
  obtain ⟨B,_,_,_,_,_,_,ht⟩ := A.legendre_open
  let r := B.x.ψ.comp u.ψ
  let T := pullback π (Sp.map r)
  let i : T ⟶ X := pullback.fst _ _
  let f : T ⟶ Sp B.Y.A := pullback.snd _ _
  have base : IsPullback i f π (Sp.map r) := .of_hasPullback _ _
  have : Smooth f := MorphismProperty.of_isPullback (P := @Smooth) base inferInstance
  have : IsProper f := MorphismProperty.of_isPullback (P := @IsProper) base inferInstance
  have : IsNoetherianRing B.Y.A := Algebra.FiniteType.isNoetherianRing J.E _
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨C,l,cx,ct,_,_,sm⟩ :=
    B.smoothing f (b.pull base) (fun k => (W.pull base).gen.reg k)
  refine ⟨J,u,C,op,pt,B.clock_pull ht l ct,?_⟩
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
#print axioms JSP1045.Prym.common_interior
