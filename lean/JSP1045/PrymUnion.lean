import JSP1045.PrymDivFlat
import JSP1045.PrymVanPoints
import OAI.NumberTheory.Transcendence.Geo.Betti.Excision

/-! Closed excision for the two sheets of a split double cover. -/
noncomputable section
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence

variable {X Y : Scheme.{0}} {L : X.Line} {s d : X.Raw} {p : Y ⟶ X} {y : Y.Raw}

lemma RootUniversal.excise [IsSeparated p] (r : RootUniversal L d p y)
    (a : X ⟶ Y) (e : a ≫ p = 𝟙 X) :
    IsProperExcision (a ≫ r.deck) a := by
  have : IsClosedImmersion (a ≫ p) := e.symm ▸ inferInstanceAs (IsClosedImmersion (𝟙 X))
  have : IsClosedImmersion a := IsClosedImmersion.of_comp _ p
  refine ⟨inferInstance,inferInstance,?_⟩
  intro k _ t n
  have g : p.pt (a.pt (p.pt t)) = p.pt t := by rw [← Scheme.pt.pt_comp,e]; rfl
  have eq : a.pt (p.pt t) = t := by
    rcases r.pt_alternative t (a.pt (p.pt t)) g.symm with l|l
    · exact l.symm
    · exact False.elim (n ⟨p.pt t,l.symm⟩)
  exact ⟨p.pt t,eq,fun z hz => a.pt_injective (hz.trans eq.symm)⟩

namespace Central
variable (D : DoubleCover L (s^2)) (hs : L.Reg s)

def top (hs : L.Reg s) : X ⟶ D.Y :=
  D.universal.map (q := 𝟙 X) (z := s) ⟨by simpa using hs,by simp⟩

abbrev bottom (hs : L.Reg s) : X ⟶ D.Y := top D hs ≫ D.universal.deck

@[simp,reassoc] lemma top_p (hs : L.Reg s) : top D hs ≫ D.p = 𝟙 X := D.universal.map_p _
@[simp,reassoc] lemma bottom_p (hs : L.Reg s) : bottom D hs ≫ D.p = 𝟙 X := by simp [bottom]
@[simp] lemma top_y (hs : L.Reg s) : (top D hs).rawMap D.y = s := D.universal.rawMap_map _
@[simp] lemma bottom_y (hs : L.Reg s) : (bottom D hs).rawMap D.y = -s := by
  simp [bottom,Scheme.Hom.comp_rawMap]

lemma excision (hs : L.Reg s) : IsProperExcision (bottom D hs) (top D hs) :=
  by
    have := (D.universal.finite_flat (hs.pow 2)).1
    exact D.universal.excise _ (top_p D hs)

abbrev meet (hs : L.Reg s) := pullback (bottom D hs) (top D hs)
abbrev node (hs : L.Reg s) : meet D hs ⟶ X := pullback.fst _ _

lemma square (hs : L.Reg s) : IsPullback (node D hs) (node D hs) (bottom D hs) (top D hs) := by
  have sq := IsPullback.of_hasPullback (bottom D hs) (top D hs)
  have g := congrArg (fun a => a ≫ D.p) sq.w
  simp only [Category.assoc,top_p,bottom,RootUniversal.deck_p,Category.comp_id] at g
  exact (show IsPullback _ _ _ _ from by rw [← g] at sq; exact sq)

lemma agree {Z : Scheme.{0}} (f : Z ⟶ X) (hs : L.Reg s) (two : IsUnit (2 : Z.Raw)) :
    f ≫ bottom D hs = f ≫ top D hs ↔ f.rawMap s = 0 := by
  constructor
  · intro h
    have e := congrArg (fun a : Z ⟶ D.Y => a.rawMap D.y) h
    simp only [Scheme.Hom.comp_rawMap,RingHom.comp_apply,top_y,RootUniversal.deck_y,map_neg] at e
    apply two.mul_right_inj.mp
    rw [mul_zero,two_mul,← neg_eq_iff_add_eq_zero]
    exact e
  · intro h
    apply D.universal.unique
    · simp
    · simp [Scheme.Hom.comp_rawMap,h]

end Central
end JSP1045.Prym
#print axioms JSP1045.Prym.Central.excision
#print axioms JSP1045.Prym.Central.square
