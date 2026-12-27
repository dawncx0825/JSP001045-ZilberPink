/-
SPDX-License-Identifier: Apache-2.0
The base change argument is adapted from OpenAI/math,
OpenAI and contributors, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
lean/OAI/NumberTheory/Transcendence/Geo/Proj/Jouanolou.lean.
-/
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.Geo.Proj.VeryAmple

/-! The functor of square roots of a section, base change, and deck involution. -/
noncomputable section
set_option maxHeartbeats 48000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence

variable {X Y Z : Scheme.{0}} {L : X.Line} {d : X.Raw} {p : Y ⟶ X} {y : Y.Raw}

structure Root (L : X.Line) (d : X.Raw) (p : Y ⟶ X) (y : Y.Raw) : Prop where
  reg : (p.lineMap L).Reg y
  sq : y ^ 2 = p.rawMap d

structure RootUniversal (L : X.Line) (d : X.Raw) (p : Y ⟶ X) (y : Y.Raw) : Prop
    extends Root L d p y where
  lift {Z : Scheme.{0}} (q : Z ⟶ X) (z : Z.Raw) :
    Root L d q z → ∃ a : Z ⟶ Y, a ≫ p = q ∧ a.rawMap y = z
  unique {Z : Scheme.{0}} (a b : Z ⟶ Y) :
    a ≫ p = b ≫ p → a.rawMap y = b.rawMap y → a = b

lemma Root.pull (h : Root L d p y) (a : Z ⟶ Y) :
    Root L d (a ≫ p) (a.rawMap y) :=
  ⟨by simpa using h.reg.pull a, by rw [← map_pow, h.sq, Scheme.Hom.comp_rawMap]; rfl⟩

lemma Root.neg (h : Root L d p y) : Root L d p (-y) :=
  ⟨h.reg.neg, by rw [neg_sq,h.sq]⟩

lemma root_comp_iff (a : Z ⟶ Y) (p : Y ⟶ X) (z : Z.Raw) :
    Root L d (a ≫ p) z ↔ Root (p.lineMap L) (p.rawMap d) a z := by
  constructor <;> rintro ⟨hr,he⟩ <;>
    exact ⟨by simpa using hr, by simpa [Scheme.Hom.comp_rawMap] using he⟩

namespace RootUniversal

lemma baseChange (h : RootUniversal L d p y)
    {X' Y' : Scheme.{0}} {a : X' ⟶ X} {b : Y' ⟶ Y} {p' : Y' ⟶ X'}
    (sq : IsPullback b p' p a) :
    RootUniversal (a.lineMap L) (a.rawMap d) p' (b.rawMap y) := by
  refine ⟨(root_comp_iff ..).mp (sq.w ▸ h.toRoot.pull b), ?_, ?_⟩
  · intro Z q z hz
    obtain ⟨g,e,he⟩ := h.lift _ _ ((root_comp_iff ..).mpr hz)
    refine ⟨sq.lift _ _ e,sq.lift_snd ..,?_⟩
    rw [← RingHom.comp_apply,← Scheme.Hom.comp_rawMap,sq.lift_fst,he]
  · intro Z f g e he
    exact sq.hom_ext (h.unique _ _
      (by rw [Category.assoc,Category.assoc,sq.w,← Category.assoc,e,Category.assoc])
      (by simpa [Scheme.Hom.comp_rawMap] using he)) e

def map (h : RootUniversal L d p y) {q : Z ⟶ X} {z : Z.Raw} (hz : Root L d q z) : Z ⟶ Y :=
  (h.lift q z hz).choose

@[reassoc, simp] lemma map_p (h : RootUniversal L d p y)
    {q : Z ⟶ X} {z : Z.Raw} (hz : Root L d q z) : h.map hz ≫ p = q :=
  (h.lift q z hz).choose_spec.1

@[simp] lemma rawMap_map (h : RootUniversal L d p y)
    {q : Z ⟶ X} {z : Z.Raw} (hz : Root L d q z) : (h.map hz).rawMap y = z :=
  (h.lift q z hz).choose_spec.2

def deck (h : RootUniversal L d p y) : Y ⟶ Y := h.map h.toRoot.neg

@[reassoc, simp] lemma deck_p (h : RootUniversal L d p y) : h.deck ≫ p = p :=
  h.map_p _

@[simp] lemma deck_y (h : RootUniversal L d p y) : h.deck.rawMap y = -y :=
  h.rawMap_map _

@[reassoc, simp] lemma deck_sq (h : RootUniversal L d p y) : h.deck ≫ h.deck = 𝟙 Y :=
  h.unique _ _ (by simp) (by simp [Scheme.Hom.comp_rawMap])

instance deck_iso (h : RootUniversal L d p y) : IsIso h.deck :=
  ⟨h.deck,h.deck_sq,h.deck_sq⟩

def equiv (h : RootUniversal L d p y)
    {q : Z ⟶ X} {z : Z.Raw} (k : RootUniversal L d q z) : Z ≅ Y where
  hom := h.map k.toRoot
  inv := k.map h.toRoot
  hom_inv_id := k.unique _ _ (by simp) (by simp [Scheme.Hom.comp_rawMap])
  inv_hom_id := h.unique _ _ (by simp) (by simp [Scheme.Hom.comp_rawMap])

end RootUniversal
end JSP1045.Prym
#print axioms JSP1045.Prym.RootUniversal.baseChange
#print axioms JSP1045.Prym.RootUniversal.deck_sq
