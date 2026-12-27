import JSP1045.PrymDivCover
import JSP1045.PrymDivMarks

/-! Equations of the smoothing, the two components over the central
divisor and the scheme-theoretic condition that the components agree. -/
noncomputable section
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence LineBundle

namespace Node

variable {X Y Z : Scheme.{0}} {L : X.Line} {s h t v : X.Raw}

def disc (s h t v : X.Raw) : X.Raw := s^2 - t * h - t^2 * v

lemma reg (hs : L.Reg s) (hh : (L^2).Reg h) (ht : (1 : X.Line).Reg t)
    (hv : (L^2).Reg v) : (L^2).Reg (disc s h t v) := by
  exact ((hs.pow 2).sub (by simpa using ht.mul hh)).sub (by simpa using (ht.pow 2).mul hv)

lemma cover {S : Scheme.{0}} {f : X ⟶ S} (a : L.IsVeryAmple f) (hs : L.Reg s)
    (hh : (L^2).Reg h) (ht : (1 : X.Line).Reg t) (hv : (L^2).Reg v) :
    Nonempty (DoubleCover L (disc s h t v)) := doubleCover a (reg hs hh ht hv)

lemma pull (g : Y ⟶ X) :
    g.rawMap (disc s h t v) = disc (g.rawMap s) (g.rawMap h) (g.rawMap t) (g.rawMap v) := by
  simp only [disc,map_sub,map_mul,map_pow]

lemma node_eq (D : DoubleCover L (disc s h t v)) :
    (D.y - D.p.rawMap s) * (D.y + D.p.rawMap s) =
      -D.p.rawMap t * (D.p.rawMap h + D.p.rawMap t * D.p.rawMap v) := by
  rw [mul_comm,← sq_sub_sq, D.universal.sq]
  simp only [disc,map_sub,map_mul,map_pow]
  ring

lemma unit_factor {R : Type} [CommRing R] [IsLocalRing R] {a b c : R}
    (ha : IsUnit a) (hb : ¬ IsUnit b) : IsUnit (a + b*c) := by
  have eq : IsUnit (a + b*c + -(b*c)) := by simpa
  exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add eq).resolve_right
    (fun m => hb (isUnit_of_mul_isUnit_left (by simpa using m : IsUnit (b*c))))

lemma face {g : Y ⟶ X} (ht : g.rawMap t = 0) (hs : L.Reg s) :
    Root L (disc s h t v) g (g.rawMap s) :=
  ⟨hs.pull g,by simp [disc,ht]⟩

variable (D : DoubleCover L (disc s h t v)) {g : Y ⟶ X} (ht : g.rawMap t = 0) (hs : L.Reg s)

def plus (ht : g.rawMap t = 0) (hs : L.Reg s) : Y ⟶ D.Y :=
  D.universal.map (face ht hs)

@[simp] lemma plus_p (ht : g.rawMap t = 0) (hs : L.Reg s) : plus D ht hs ≫ D.p = g :=
  D.universal.map_p _

@[simp] lemma plus_y (ht : g.rawMap t = 0) (hs : L.Reg s) : (plus D ht hs).rawMap D.y = g.rawMap s :=
  D.universal.rawMap_map _

/-- The equalizer of the two components on the face is the vanishing
scheme of s there, tested on arbitrary schemes including nonreduced ones. -/
lemma meet (ht : g.rawMap t = 0) (hs : L.Reg s) (q : Z ⟶ Y) (two : IsUnit (2 : Z.Raw)) :
    q ≫ plus D ht hs = q ≫ plus D ht hs ≫ D.universal.deck ↔ (q ≫ g).rawMap s = 0 := by
  have e : (q ≫ plus D ht hs ≫ D.universal.deck).rawMap D.y = -(q ≫ g).rawMap s := by
    simp [Scheme.Hom.comp_rawMap]
  have a : (q ≫ plus D ht hs).rawMap D.y = (q ≫ g).rawMap s := by
    simp [Scheme.Hom.comp_rawMap]
  constructor
  · intro hx
    rw [hx,e] at a
    apply two.mul_right_inj.mp
    rw [mul_zero,two_mul,← neg_eq_iff_add_eq_zero]
    exact a
  · intro hx
    apply D.universal.unique
    · simp
    · rw [e,a,hx,neg_zero]

end Node
end JSP1045.Prym
#print axioms JSP1045.Prym.Node.cover
#print axioms JSP1045.Prym.Node.node_eq
#print axioms JSP1045.Prym.Node.meet
