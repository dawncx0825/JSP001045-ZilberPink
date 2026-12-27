import JSP1045.PrymVanPacket

/-! The universal system represents all pulled-back branch covers.
The comparison square commutes with both deck involutions. -/
noncomputable section
set_option maxHeartbeats 110000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Limits Scheme
open OAI.NumberTheory.Transcendence

lemma RootUniversal.pull_square {X Y U V : Scheme.{0}}
    {L : X.Line} {d : X.Raw} {p : Y ⟶ X} {y : Y.Raw} (h : RootUniversal L d p y)
    {A : U.Line} {a : U.Raw} {q : V ⟶ U} {z : V.Raw} (k : RootUniversal A a q z)
    (i : U ⟶ X) (e : i.lineMap L = A) (f : i.rawMap d = a) :
    ∃ j : V ⟶ Y, IsPullback j q p i ∧ j.rawMap y = z ∧ k.deck ≫ j = j ≫ h.deck := by
  subst A a
  have r := h.baseChange (IsPullback.of_hasPullback p i)
  let E := r.equiv k
  let j := E.hom ≫ pullback.fst p i
  have eq : E.hom ≫ pullback.snd p i = q := r.map_p k.toRoot
  have w : j ≫ p = q ≫ i := by rw [show j = _ ≫ _ from rfl,Category.assoc,
    pullback.condition,← Category.assoc,eq]
  have v : j.rawMap y = z := by
    rw [show j = _ ≫ _ from rfl,Hom.comp_rawMap,RingHom.comp_apply]
    exact r.rawMap_map k.toRoot
  refine ⟨j,IsPullback.of_iso_pullback ⟨w⟩ E rfl eq,v,h.unique _ _ ?_ ?_⟩
  · rw [Category.assoc,w,← Category.assoc,k.deck_p,Category.assoc,h.deck_p,w]
  · simp only [Hom.comp_rawMap,RingHom.comp_apply,h.deck_y,v,k.deck_y,map_neg]

namespace BranchSystem
open DoubleCover

variable {R B : Type} [CommRing R] [CommRing B] {X : SchFT R}
    {L : X.X.Line} {s h : X.X.Raw} (W : BranchSystem L s h X.π)

lemma has_system : Nonempty W.system := by
  obtain ⟨Y,p,y,hp,rt⟩ := Quad.representable (W.basisGen.pull W.forgetParam)
    (delta_regular W.w W.gen.reg)
  exact ⟨⟨Y,p,y,rt⟩⟩

def param (r : R →+* B) (c : W.ι → B) :=
  AffineSpace.homOfRaw (Sp.map r) (fun i => Sp.raw (c i))
    (fun _ _ _ => Sp.regAt_raw ..)

lemma param_raw (r : R →+* B) (c : W.ι → B) (i : W.ι) :
    (W.param r c).rawMap (AffineSpace.raw (Sp R) i) = Sp.raw (c i) :=
  AffineSpace.rawMap_homOfRaw (Sp.map r) (fun i => Sp.raw (c i))
    (fun _ _ _ => Sp.regAt_raw ..) i

lemma param_over (r : R →+* B) (c : W.ι → B) : W.param r c ≫ W.target = Sp.map r :=
  AffineSpace.homOfRaw_over ..

lemma param_pt (r : R →+* B) (c : W.ι → B) (x : (Sp B).pt ℂ) :
    (W.param r c).pt x = AffineSpace.pt ((Sp.map r).pt x) (x.toRingHom ∘ c) := by
  apply AffineSpace.pt_ext
  · rw [AffineSpace.pt_over,← pt.pt_comp,W.param_over]
  · intro i
    rw [AffineSpace.ptCoord_pt,← AffineSpace.eval_raw,pt.eval_pt,param_raw,Sp.eval_raw]
    rfl

lemma param_square {T : Scheme.{0}} {q : T ⟶ X.X} {p : T ⟶ Sp B} {r : R →+* B}
    (sq : IsPullback q p X.π (Sp.map r)) (c : W.ι → B) :
    ∃ i : T ⟶ 𝔸(W.ι;X.X), IsPullback i p W.paramMap (W.param r c) ∧
      i ≫ W.forgetParam = q ∧
      i.rawMap (delta W.w) = p.linCombo c (fun j => q.rawMap (W.w j)) := by
  let H := (AffineSpace.isPullback_map (n := W.ι) X.π).flip
  have e : q ≫ X.π = (p ≫ W.param r c) ≫ W.target := by
    rw [Category.assoc,W.param_over,sq.w]
  let i := H.lift _ _ e
  have l : i ≫ W.forgetParam = q := H.lift_fst ..
  have t : i ≫ W.paramMap = p ≫ W.param r c := H.lift_snd ..
  have hi : IsPullback i p W.paramMap (W.param r c) := by
    apply IsPullback.of_right _ t H
    rw [l,W.param_over]
    exact sq
  refine ⟨i,hi,l,?_⟩
  have m (j) : i.rawMap (AffineSpace.raw X.X j) = p.spCoord (c j) := by
    rw [← AffineSpace.rawMap_map X.π j,← RingHom.comp_apply,← Hom.comp_rawMap,
      show i ≫ _ = _ from t,Hom.comp_rawMap,RingHom.comp_apply,param_raw]
    rfl
  simp only [delta,map_sum,map_mul,m,← RingHom.comp_apply,← Hom.comp_rawMap]
  unfold Hom.linCombo
  apply Finset.sum_congr rfl
  intro j _
  rw [show i ≫ _ = _ from l]

lemma system_square (D : W.system) {T : Scheme.{0}} {q : T ⟶ X.X} {p : T ⟶ Sp B}
    {r : R →+* B} (sq : IsPullback q p X.π (Sp.map r)) (c : W.ι → B)
    (E : DoubleCover (q.lineMap L) (p.linCombo c (fun j => q.rawMap (W.w j)))) :
    ∃ j : E.Y ⟶ D.Y, IsPullback j (E.p ≫ p) (D.p ≫ W.paramMap) (W.param r c) ∧
      j ≫ D.p ≫ W.forgetParam = E.p ≫ q ∧ j.rawMap D.y = E.y ∧
      E.universal.deck ≫ j = j ≫ D.universal.deck := by
  obtain ⟨i,hi,l,e⟩ := W.param_square sq c
  have gl : i.lineMap (W.forgetParam.lineMap L) = q.lineMap L := by rw [← l];simp
  obtain ⟨j,hj,m,n⟩ := D.universal.pull_square E.universal i gl e
  exact ⟨j,hj.paste_vert hi,by rw [← Category.assoc,hj.w,Category.assoc,l],m,n⟩

end BranchSystem
end JSP1045.Prym
#print axioms JSP1045.Prym.BranchSystem.system_square
