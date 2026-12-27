import JSP1045.PrymDivSlide
import JSP1045.PrymDivDeck
import JSP1045.PrymGeometric

/-! Base change of the actual interior across a reparameterization.
The square commutes with the involution on both sides. -/
noncomputable section
set_option maxHeartbeats 460000
namespace JSP1045.Prym.InteriorCover
open AlgebraicGeometry CategoryTheory Limits Scheme
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi

variable {K H J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass H K}
    {B : FreeBase (hallChart H) W.ι} {C : FreeBase (hallChart J) W.ι}
    (P : InteriorCover W u B) {v : Pass J H} {f : Pass C.star.U.H B.star.U.H}

theorem rechart (a : B.Slide C v f) :
    ∃ (Q : InteriorCover W (u.comp v) C) (j : SFT.Cart (Sp.map f.ψ) Q.curve P.curve),
      j.Comm j Q.flip P.flip := by
  let r := Sp.map f.ψ
  let k := pullback.fst P.p r
  let g := pullback.snd P.p r
  have sq : IsPullback k g P.p r := .of_hasPullback _ _
  have eq : (C.star.loc.ψ.comp C.x.ψ).comp (u.comp v).ψ = f.ψ.comp P.baseRing := by
    apply RingHom.ext
    intro z
    exact (DFunLike.congr_fun (congrArg PeriodBounds.MarkedSystems.Hom.ψ a.base) (u.ψ z)).symm
  have pb : IsPullback (k ≫ P.q) g X.π
      (Sp.map ((C.star.loc.ψ.comp C.x.ψ).comp (u.comp v).ψ)) := by
    rw [eq,Sp.map_comp]
    exact sq.paste_horiz P.pb
  let c := C.star.loc.ψ ∘ C.branch ((u.comp v).ψ ∘ W.c) ((u.comp v).ψ ∘ W.a)
  have ce : f.ψ ∘ P.branch = c := funext (a.branch (u.ψ ∘ W.c) (u.ψ ∘ W.a))
  let d := g.linCombo c (fun i => (k ≫ P.q).rawMap (W.w i))
  have de : k.rawMap (P.p.linCombo P.branch (fun i => P.q.rawMap (W.w i))) = d := by
    rw [Scheme.Hom.rawMap_linCombo _ _ _ _ _ _ sq.w,ce]
    simp only [d,Scheme.Hom.comp_rawMap,RingHom.comp_apply]
  let j := pullback.fst P.D.p k
  let q := pullback.snd P.D.p k
  have ds : IsPullback j q P.D.p k := .of_hasPullback _ _
  have coverSq := ds.paste_vert sq
  have U : RootUniversal ((k ≫ P.q).lineMap L) d q (j.rawMap P.D.y) := by
    rw [← de,show (k ≫ P.q).lineMap L = k.lineMap (P.q.lineMap L) by simp]
    exact P.D.universal.baseChange ds
  have : IsProjective q := IsProjective.of_isPullback ds inferInstance
  let D : DoubleCover ((k ≫ P.q).lineMap L) d := ⟨_,q,j.rawMap P.D.y,U⟩
  have := P.finite
  have := P.flat
  have := P.surjective
  have deg (y) : q.finrank y = 2 := by
    rw [show q = pullback.snd P.D.p k from rfl,Scheme.Hom.finrank_pullback_snd]
    exact P.degree _
  let Q : InteriorCover W (u.comp v) C :=
    ⟨_,k ≫ P.q,g,pb,D,MorphismProperty.of_isPullback (P := @Smooth) coverSq P.smooth,
      MorphismProperty.of_isPullback (P := @IsProper) coverSq P.proper,
      MorphismProperty.of_isPullback (P := @IsFinite) ds P.finite,
      MorphismProperty.of_isPullback (P := @Flat) ds P.flat,
      MorphismProperty.of_isPullback (P := @Surjective) ds P.surjective,deg⟩
  refine ⟨Q,⟨j,coverSq⟩,?_⟩
  change U.deck ≫ j = j ≫ P.D.universal.deck
  apply P.D.universal.unique
  · rw [Category.assoc,ds.w,← Category.assoc,U.deck_p,Category.assoc,P.D.universal.deck_p,ds.w]
  · rw [Scheme.Hom.comp_rawMap,RingHom.comp_apply,U.deck_y,Scheme.Hom.comp_rawMap,RingHom.comp_apply,
      P.D.universal.deck_y,map_neg]

end JSP1045.Prym.InteriorCover
#print axioms JSP1045.Prym.InteriorCover.rechart
end

/-! The reparameterized family still carries all the marked sections
and the Legendre clock required for induction. -/
noncomputable section
set_option maxHeartbeats 270000
namespace JSP1045.Prym.MarkedSmoothing
open AlgebraicGeometry CategoryTheory Function SFT
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi

variable {K : Hall} {X : SNC K.A} {I : Type}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ} (Z : MarkedSmoothing X z N)

lemma injective_anchor : Injective Z.J.a.toRingHom := by
  obtain ⟨r,p⟩ := Z.localize
  let := Z.u.ψ.toAlgebra
  have := p.away
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  obtain ⟨n,b,hb⟩ := IsLocalization.Away.surj r y
  have e : Z.B.a b = 0 := by
    have j := DFunLike.congr_fun Z.point.anchored b
    rw [← j]
    change Z.J.a.toRingHom (algebraMap Z.B.A Z.J.A b) = 0
    rw [← hb,map_mul,hy,zero_mul]
  have h : b = 0 := Z.inj (e.trans (map_zero _).symm)
  rw [h,map_zero] at hb
  exact (mul_eq_zero.mp hb).resolve_right (p.unit.pow n).ne_zero

theorem avoid (r : Z.C.star.U.A) (hr : r ≠ 0) :
    ∃ (Y : MarkedSmoothing X z N) (f : Pass Y.C.star.U.H Z.C.star.U.H)
      (j : SFT.Cart (Sp.map f.ψ) Y.cov.curve Z.cov.curve), IsUnit (f.ψ r) ∧
      f.ψ Z.C.time = Y.C.time ∧ j.Comm j Y.cov.flip Z.cov.flip := by
  obtain ⟨J,u,C,p,op,pu,a,unit⟩ := Z.C.slide Z.injective_anchor r hr
  obtain ⟨Q,j,hj⟩ := Z.cov.rechart a
  have tm : IsUnit (C.time^2-1) := by
    simpa only [map_sub,map_pow,map_one,a.time] using Z.time.map p.ψ
  obtain ⟨leg,ell,pull,spec,span⟩ := C.clock tm
  let Y : MarkedSmoothing X z N :=
    ⟨Z.B,Z.g,Z.Z,Z.w,Z.a,Z.dg,Z.pg,Z.inj,Z.marks,Z.m,Z.W,J,Z.u.comp u,C,
      Z.localize.comp op,Z.point.comp pu,tm,Q,leg,ell,pull,spec,span⟩
  exact ⟨Y,p,j,unit,a.time,hj⟩

end JSP1045.Prym.MarkedSmoothing
#print axioms JSP1045.Prym.MarkedSmoothing.avoid
