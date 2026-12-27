import JSP1045.PrymRepointData
import JSP1045.PrymDivAvoid

/-! Pull back the total curve while re-expressing the two branch
polynomials in a new model of the base curve. The deck map is preserved. -/
noncomputable section
set_option maxHeartbeats 360000
namespace JSP1045.Prym.InteriorCover
open AlgebraicGeometry CategoryTheory SFT Scheme
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems

variable {K H J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass H K} {w : Pass J H}
    {C : FreeBase (hallChart J) W.ι}
    {Z : SchFT H.A} {M : Z.X.Line} {s' h' : Z.X.Raw}

theorem align (P : InteriorCover W (u.comp w) C)
    (t : Cart (Sp.map u.ψ) Z X) (l : t.hom.lineMap L = M)
    (hs : t.hom.rawMap s = s') (hh : t.hom.rawMap h = h') :
    ∃ Q : InteriorCover (Repoint.branches (W.pull t.pb) l hs hh) w C,
      Q.curve = P.curve ∧ HEq Q.flip P.flip := by
  let b := (C.star.loc.ψ.comp C.x.ψ).comp w.ψ
  have sq : IsPullback P.q P.p X.π (Sp.map b ≫ Sp.map u.ψ) := by
    rw [← Sp.map_comp]
    exact P.pb
  let i := t.pb.lift P.q (P.p ≫ Sp.map b) (sq.w.trans (Category.assoc ..).symm)
  have iq : i ≫ t.hom = P.q := t.pb.lift_fst ..
  have ip : i ≫ Z.π = P.p ≫ Sp.map b := t.pb.lift_snd ..
  have pb : IsPullback i P.p Z.π (Sp.map b) := by
    refine IsPullback.of_right ?_ ip t.pb
    rw [iq]
    exact sq
  let W' := Repoint.branches (W.pull t.pb) l hs hh
  let d := P.p.linCombo (C.star.loc.ψ ∘ C.branch (w.ψ ∘ W'.c) (w.ψ ∘ W'.a))
    (fun k => i.rawMap (W'.w k))
  have U : RootUniversal (i.lineMap M) d P.D.p P.D.y := by
    have le : i.lineMap M = P.q.lineMap L := by rw [← l,← iq];simp
    have e : (fun k : W.ι => i.rawMap (W'.w k)) = (fun k => P.q.rawMap (W.w k)) := by
      funext k
      rw [← iq,Scheme.Hom.comp_rawMap]
      rfl
    rw [le]
    unfold d
    erw [e]
    exact P.D.universal
  let D : DoubleCover (i.lineMap M) d := ⟨_,P.D.p,P.D.y,U⟩
  let Q : InteriorCover W' w C :=
    ⟨P.Y,i,P.p,pb,D,P.smooth,P.proper,P.finite,P.flat,P.surjective,P.degree⟩
  refine ⟨Q,rfl,heq_of_eq ?_⟩
  apply SFT.Hom.ext'
  change U.deck = P.D.universal.deck
  exact P.D.universal.unique _ _ (U.deck_p.trans P.D.universal.deck_p.symm)
    (U.deck_y.trans P.D.universal.deck_y.symm)

end JSP1045.Prym.InteriorCover
#print axioms JSP1045.Prym.InteriorCover.align
