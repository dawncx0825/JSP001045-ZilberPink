import JSP1045.PrymTime
import JSP1045.PrymNode
import JSP1045.PrymDivFlat

/-! Separation of the étale locus from the nodes on the central fiber. -/
noncomputable section
namespace JSP1045.Prym.Node
open AlgebraicGeometry CategoryTheory IsLocalRing Filter Topology
open OAI.NumberTheory.Transcendence LineBundle

variable {X : Scheme.{0}} {L : X.Line} {s h t v : X.Raw}

lemma unit_iff {R : Type} [CommRing R] [IsLocalRing R] {a b c d : R}
    (nc : ¬ IsUnit c) : IsUnit (a^2-c*b-c^2*d) ↔ IsUnit a := by
  have e : a^2-c*b-c^2*d = a*a+c*(-b-c*d) := by ring
  rw [e]
  exact ⟨fun w => isUnit_of_mul_isUnit_left
    ((isUnit_or_isUnit_of_isUnit_add w).resolve_right
      (fun m => nc (isUnit_of_mul_isUnit_left m))),fun w => unit_factor (w.mul w) nc⟩

lemma factor {R : Type} [CommRing R] [IsLocalRing R] {a b c d z : R}
    (e : (z-a)*(z+a) = -c*(b+c*d)) (na : ¬ IsUnit a) (nc : ¬ IsUnit c)
    (hb : IsUnit b) : ¬ IsUnit (z-a) ∧ ∃ u : R, IsUnit u ∧ c = u*(z-a)*(z+a) := by
  have nz : ¬ IsUnit z := by
    intro hz
    have u : IsUnit (z+a) := by simpa using (unit_factor (c := (1 : R)) hz na)
    have w : IsUnit (z-a) := by simpa [sub_eq_add_neg] using
      (unit_factor (c := (-1 : R)) hz na)
    have q := w.mul u
    rw [e] at q
    exact nc (by simpa using isUnit_of_mul_isUnit_left q)
  refine ⟨fun q => ?_,?_⟩
  · rw [sub_eq_add_neg] at q
    exact na (by simpa using (isUnit_or_isUnit_of_isUnit_add q).resolve_left nz)
  · obtain ⟨u,hu⟩ := unit_factor (c := d) hb nc
    refine ⟨-↑(u⁻¹), (u⁻¹).isUnit.neg, ?_⟩
    rw [mul_assoc,e,← hu]
    calc
      c = c * (↑u⁻¹ * ↑u) := by simp
      _ = _ := by ring

variable (D : DoubleCover L (disc s h t v))

lemma crossing (x : D.Y) (ns : ¬ IsUnit (s (D.p x))) (nt : ¬ IsUnit (t (D.p x)))
    (hh : IsUnit (h (D.p x))) :
    ¬ IsUnit ((D.y - D.p.rawMap s) x) ∧ ∃ u : D.Y.Os x, IsUnit u ∧
      D.p.rawMap t x = u*((D.y - D.p.rawMap s) x)*((D.y + D.p.rawMap s) x) := by
  apply factor (a := D.p.rawMap s x) (z := D.y x)
    (b := D.p.rawMap h x) (d := D.p.rawMap v x)
  · exact congrFun (node_eq D) x
  · exact fun w => ns ((isUnit_map_iff (D.p.mapOs x) _).mp w)
  · exact fun w => nt ((isUnit_map_iff (D.p.mapOs x) _).mp w)
  · exact hh.map (D.p.mapOs x)

end JSP1045.Prym.Node
#print axioms JSP1045.Prym.Node.crossing
