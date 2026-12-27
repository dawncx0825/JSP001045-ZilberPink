import JSP1045.PrymDivDeck

/-! The actual projective family over the entire time chart. The
punctured comparison is an isomorphism over the open chart and
commutes with the deck involutions and with the root coordinates. -/
noncomputable section
set_option maxHeartbeats 160000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Limits Scheme
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi

variable {K J : Hall} {X : Scheme.{0}} {π : X ⟶ Sp K.A}
    {L : X.Line} {s h : X.Raw} (W : BranchSystem L s h π)
    (u : Pass J K) (C : FreeBase (hallChart J) W.ι)

structure WholeCover where
  Y : Scheme.{0}
  q : Y ⟶ X
  p : Y ⟶ Sp C.Y.A
  pb : IsPullback q p π (Sp.map (C.x.ψ.comp u.ψ))
  D : DoubleCover (q.lineMap L)
    (C.family p (q.rawMap s) (q.rawMap h) (fun i => q.rawMap (W.w i)))
  transverse : Transverse p (q.lineMap L) (q.rawMap s) (q.rawMap h)
  [smooth : Smooth p]
  [proper : IsProper p]

attribute [instance] WholeCover.smooth WholeCover.proper

theorem whole_cover [Smooth π] [IsProper π] (b : Transverse π L s h) :
    Nonempty (WholeCover W u C) := by
  have sq := IsPullback.of_hasPullback π (Sp.map (C.x.ψ.comp u.ψ))
  obtain ⟨D,_⟩ := C.family_cover _ (b.pull sq) (fun i => (W.pull sq).gen.reg i)
  exact ⟨⟨_,_,_,sq,D,b.pull sq⟩⟩

namespace WholeCover
variable {W u C} (F : WholeCover W u C)

abbrev disc := C.family F.p (F.q.rawMap s) (F.q.rawMap h) (fun i => F.q.rawMap (W.w i))
abbrev time := F.p.spCoord C.t
abbrev param := C.combine F.p C.k (fun i => F.q.rawMap (W.w i))

lemma reg : ((F.q.lineMap L)^2).Reg F.disc :=
  C.family_reg F.p F.transverse (fun i => (W.pull F.pb).gen.reg i)

lemma finite : IsFinite F.D.p := (F.D.universal.finite_flat F.reg).1
lemma flat : Flat F.D.p := (F.D.universal.finite_flat F.reg).2
lemma surjective : Surjective F.D.p := F.D.universal.surjective F.reg
lemma degree (y) : F.D.p.finrank y = 2 := F.D.universal.rank F.reg y

def curve : SchFT C.Y.A := by
  have := F.finite
  have := F.proper
  have : IsProper (F.D.p ≫ F.p) := inferInstance
  have : IsSFT (F.D.p ≫ F.p) := {}
  exact ⟨F.D.Y,F.D.p ≫ F.p⟩

instance curve_proper : IsProper F.curve.π := by
  have := F.finite
  have := F.proper
  exact inferInstanceAs (IsProper (F.D.p ≫ F.p))

def flip : F.curve ⟶ F.curve :=
  ⟨F.D.universal.deck,show F.D.universal.deck ≫ F.D.p ≫ F.p = F.D.p ≫ F.p by
    rw [← Category.assoc,F.D.universal.deck_p]⟩

lemma flip_sq : F.flip ≫ F.flip = 𝟙 _ := by
  apply SFT.Hom.ext'
  exact F.D.universal.deck_sq

lemma equation : (F.D.y - F.D.p.rawMap (F.q.rawMap s)) * (F.D.y + F.D.p.rawMap (F.q.rawMap s)) =
    -F.D.p.rawMap F.time * (F.D.p.rawMap (F.q.rawMap h) + F.D.p.rawMap F.time * F.D.p.rawMap F.param) :=
  Node.node_eq F.D

lemma square {A : Type} [CommRing A] (f : C.Y.A →+* A) {Z : Scheme.{0}} {k : Z ⟶ X}
    {r : Z ⟶ Sp A} (e : IsPullback k r π (Sp.map (f.comp (C.x.ψ.comp u.ψ)))) :
    ∃ i : Z ⟶ F.Y, IsPullback i r F.p (Sp.map f) ∧ i ≫ F.q = k := by
  rw [Sp.map_comp] at e
  let i := F.pb.lift k (r ≫ Sp.map f) (e.w.trans (Category.assoc ..).symm)
  have iq : i ≫ F.q = k := F.pb.lift_fst ..
  have ip : i ≫ F.p = r ≫ Sp.map f := F.pb.lift_snd ..
  refine ⟨i,IsPullback.of_right ?_ ip F.pb,iq⟩
  rw [iq]
  exact e

end WholeCover

namespace WholeCover
variable {A : SchFT K.A} {M : A.X.Line} {b r : A.X.Raw}
    {W : BranchSystem M b r A.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}
    (F : WholeCover W u C) (P : InteriorCover W u C)

theorem star_full :
    ∃ (i : P.Y ⟶ F.Y) (a : SFT.Cart (Sp.map C.star.loc.ψ) P.curve F.curve),
      IsPullback i P.p F.p (Sp.map C.star.loc.ψ) ∧ i ≫ F.q = P.q ∧
      IsPullback a.hom P.D.p F.D.p i ∧ a.hom.rawMap F.D.y = P.D.y ∧ a.Comm a P.flip F.flip := by
  obtain ⟨i,pb,iq⟩ := F.square C.star.loc.ψ P.pb
  have le : i.lineMap (F.q.lineMap M) = P.q.lineMap M := by rw [← iq];simp
  have eq : i.rawMap F.disc = P.p.linCombo P.branch (fun j => P.q.rawMap (W.w j)) := by
    rw [disc,C.interior_eq F.p _ _ _ (C := C) (l := .id _) rfl rfl pb]
    rw [← FreeBase.linear_identity W C u.ψ P.pb.w]
    simp only [FreeBase.interior,← RingHom.comp_apply,← Scheme.Hom.comp_rawMap,iq]
  obtain ⟨j,sq,ey,co⟩ := F.D.universal.pull_square P.D.universal i le eq
  exact ⟨i,⟨j,sq.paste_vert pb⟩,pb,iq,sq,ey,co⟩

theorem star_cart :
    ∃ a : SFT.Cart (Sp.map C.star.loc.ψ) P.curve F.curve, a.Comm a P.flip F.flip := by
  obtain ⟨_,a,_,_,_,_,k⟩ := F.star_full P
  exact ⟨a,k⟩

end WholeCover
end JSP1045.Prym
#print axioms JSP1045.Prym.whole_cover
#print axioms JSP1045.Prym.WholeCover.star_full
