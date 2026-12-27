import JSP1045.PrymDivWhole
import JSP1045.PrymCentralFiber

/-! The face of the complete covering, with both component maps.
All comparisons use arbitrary test schemes, including the full base
of the family of nodes. -/
noncomputable section
set_option maxHeartbeats 230000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi

namespace Central
variable {X Y : Scheme.{0}} {L : X.Line} {s : X.Raw}
    (D : DoubleCover L (s^2)) (hs : L.Reg s) (i : Y ⟶ X)
    (E : DoubleCover (i.lineMap L) ((i.rawMap s)^2))

structure Over (j : E.Y ⟶ D.Y) : Prop where
  pb : IsPullback j E.p D.p i
  value : j.rawMap D.y = E.y
  deck : E.universal.deck ≫ j = j ≫ D.universal.deck
  plus : top E (hs.pull i) ≫ j = i ≫ top D hs
  minus : bottom E (hs.pull i) ≫ j = i ≫ bottom D hs

theorem over_exists : ∃ j : E.Y ⟶ D.Y, Over D hs i E j := by
  obtain ⟨j,pb,ey,deck⟩ := D.universal.pull_square E.universal i rfl (map_pow i.rawMap s 2)
  have t : top E (hs.pull i) ≫ j = i ≫ top D hs := by
    apply D.universal.unique
    · rw [Category.assoc,pb.w,← Category.assoc,top_p,Category.assoc,top_p,Category.id_comp,Category.comp_id]
    · simp only [Scheme.Hom.comp_rawMap,RingHom.comp_apply,ey,top_y]
  refine ⟨j,pb,ey,deck,t,?_⟩
  unfold bottom
  rw [Category.assoc,deck,← Category.assoc,t,Category.assoc]

end Central
open Central

namespace WholeCover
variable {K J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}
    (F : WholeCover W u C) (hs : L.Reg s) (D : DoubleCover L (s^2))
    {R : Type} [CommRing R] (e : C.Y.A →+* R)

structure Face where
  Z : SchFT R
  b : SFT.Cart (Sp.map (e.comp (C.x.ψ.comp u.ψ))) Z X
  i : Z.X ⟶ F.Y
  pb : IsPullback i Z.π F.p (Sp.map e)
  iq : i ≫ F.q = b.hom
  E : DoubleCover (b.hom.lineMap L) ((b.hom.rawMap s)^2)
  a : SFT.Cart (Sp.map e) (total (X := Z) E (hs.pull b.hom)) F.curve
  c : SFT.Cart (Sp.map (e.comp (C.x.ψ.comp u.ψ))) (total (X := Z) E (hs.pull b.hom))
    (total (X := X) D hs)
  root : IsPullback a.hom E.p F.D.p i
  value : a.hom.rawMap F.D.y = E.y
  flip : a.Comm a (switch E (hs.pull b.hom)) F.flip
  previous : Central.Over D hs b.hom E c.hom

theorem face_cart (he : e C.t = 0) : Nonempty (F.Face hs D e) := by
  let m := Sp.map (e.comp (C.x.ψ.comp u.ψ))
  let Z := X.baseChange m
  let b : SFT.Cart m Z X := X.cart m
  obtain ⟨i,pb,iq⟩ := F.square e b.pb
  have le : i.lineMap (F.q.lineMap L) = b.hom.lineMap L := by rw [← iq];simp
  have t : i.rawMap F.time = 0 := by
    rw [time,← Scheme.Hom.comp_spCoord,pb.w,Scheme.Hom.spCoord_comp_map,he,map_zero]
  have eq : i.rawMap F.disc = (b.hom.rawMap s)^2 := by
    rw [disc,FreeBase.family,Node.pull]
    simp only [Node.disc,show i.rawMap (F.p.spCoord C.t) = 0 from t,zero_mul,sub_zero,
      zero_pow (by decide : 2 ≠ 0),← RingHom.comp_apply,← Scheme.Hom.comp_rawMap,iq]
  obtain ⟨A,p,y,hp,r⟩ := Quad.representable (W.basisGen.pull b.hom) ((hs.pull b.hom).pow 2)
  let E : DoubleCover (b.hom.lineMap L) ((b.hom.rawMap s)^2) := ⟨A,p,y,r⟩
  obtain ⟨a,sq,ey,co⟩ := F.D.universal.pull_square E.universal i le eq
  obtain ⟨j,w⟩ := over_exists D hs b.hom E
  exact ⟨⟨Z,b,i,pb,iq,E,⟨a,sq.paste_vert pb⟩,⟨j,w.pb.paste_vert b.pb⟩,sq,ey,co,w⟩⟩

end WholeCover

namespace MarkedSmoothing

variable {K : Hall} {X : SNC K.A} {I : Type} {z : I → (SFT.base (Sp K.A) ⟶ X.U)}
    {N : ℕ} (Z : MarkedSmoothing X z N)

abbrev CompactSplit := DoubleCover Z.m.L (Z.m.s^2)

lemma compact_split : Nonempty Z.CompactSplit := doubleCover Z.m.transverse.ample
  (Z.m.transverse.sr.pow 2)

theorem split_open (D : Z.CompactSplit) (E : Z.Split) :
    ∃ j : total (X := Z.Z.U) E Z.reg ⟶ total (X := Z.Z.bar) D Z.m.transverse.sr,
      IsOpenImmersion j.hom ∧ Central.Over D Z.m.transverse.sr Z.Z.j.hom E j.hom := by
  obtain ⟨j,w⟩ := over_exists D Z.m.transverse.sr Z.Z.j.hom E
  have h : j ≫ D.p ≫ Z.Z.bar.π = E.p ≫ Z.Z.U.π := by
    rw [← Category.assoc,w.pb.w,Category.assoc,Z.Z.j.over]
  exact ⟨⟨j,h⟩,MorphismProperty.of_isPullback (P := @IsOpenImmersion) w.pb.flip inferInstance,w⟩

lemma whole : Nonempty (WholeCover Z.W Z.u Z.C) := whole_cover Z.W Z.u Z.C Z.m.transverse

end MarkedSmoothing
end JSP1045.Prym
#print axioms JSP1045.Prym.WholeCover.face_cart
#print axioms JSP1045.Prym.MarkedSmoothing.split_open
#print axioms JSP1045.Prym.MarkedSmoothing.whole
