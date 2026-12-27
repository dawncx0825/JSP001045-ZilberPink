import JSP1045.PrymDivCover
import OAI.NumberTheory.Transcendence.Geo.An.Proper

/-! Pointwise coordinates on a double cover, without trivializing
the underlying line bundle globally. -/
noncomputable section
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence LineBundle
open Set Filter Topology

variable {k : Type} [Field k] {X Y : Scheme.{0}} {L : X.Line}
    {p : Y ⟶ X} {d : X.Raw} {y : Y.Raw}

lemma field_regular (s : (Sp k).Raw) (x : Sp k) : (Sp k).RegAt x s := by
  obtain ⟨r,hr,he⟩ := (Sp k).exists_regAt (s x)
  have e : r = s := funext fun a => by obtain rfl := Subsingleton.elim a x;exact he
  exact e ▸ hr

lemma raw_eval (x : X.pt k) (s : X.Raw) : Sp.raw (x.eval s) = x.hom.rawMap s := by
  obtain ⟨a,ha⟩ := Sp.exists_raw (x.hom.rawMap s) (fun z _ => field_regular _ z)
  suffices x.eval s = a by rw [this,ha]
  calc
    _ = (x.hom.pt (Sp.pt (RingHom.id k))).eval s := by rw [Scheme.pt.pt_hom_id]
    _ = a := by rw [Scheme.pt.eval_pt,← ha,Sp.eval_raw,Sp.toRingHom_pt];rfl

namespace RootUniversal
variable (h : RootUniversal L d p y)
include h

lemma pt_eq (b : Y.pt k) : b.eval y ^ 2 = (p.pt b).eval d := by
  rw [← map_pow,h.sq,Scheme.pt.eval_pt]

lemma pt_full (a : X.pt k) (w : k) (hw : w ^ 2 = a.eval d) :
    ∃ b : Y.pt k, p.pt b = a ∧ b.eval y = w := by
  have r : Root L d a.hom (Sp.raw w) := by
    refine ⟨fun z => ?_,by rw [← map_pow,hw,raw_eval]⟩
    obtain ⟨u,hu⟩ := (a.hom.lineMap L).exists_frame' z
    exact hu.frame_iff'.mpr (field_regular _ _)
  let b : Y.pt k := ⟨h.map r⟩
  refine ⟨b,Scheme.pt.ext (h.map_p r),Sp.raw_injective ?_⟩
  rw [raw_eval]
  exact h.rawMap_map r

lemma pt_ext (a b : Y.pt k) (e : p.pt a = p.pt b) (r : a.eval y = b.eval y) :
    a = b := by
  apply Scheme.pt.ext
  apply h.unique _ _ (congrArg Scheme.pt.hom e)
  rw [← raw_eval,← raw_eval,r]

lemma pt_deck (b : Y.pt k) :
    p.pt (h.deck.pt b) = p.pt b ∧ (h.deck.pt b).eval y = -b.eval y := by
  rw [← Scheme.pt.pt_comp,h.deck_p,Scheme.pt.eval_pt,h.deck_y,map_neg]
  exact ⟨rfl,rfl⟩

lemma pt_alternative (a b : Y.pt k) (e : p.pt a = p.pt b) :
    a = b ∨ a = h.deck.pt b := by
  have sq : a.eval y ^ 2 = b.eval y ^ 2 := by rw [h.pt_eq,h.pt_eq,e]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with k|k
  · exact Or.inl (h.pt_ext _ _ e k)
  · exact Or.inr (h.pt_ext _ _ (e.trans (h.pt_deck _).1.symm) (k.trans (h.pt_deck _).2.symm))

end RootUniversal
end JSP1045.Prym
#print axioms JSP1045.Prym.RootUniversal.pt_full
#print axioms JSP1045.Prym.RootUniversal.pt_alternative
