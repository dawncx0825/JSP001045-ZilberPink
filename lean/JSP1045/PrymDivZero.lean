import JSP1045.PrymDivHall
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced

/-! Scheme-theoretic vanishing along the marks and along each boundary
component, including all their pullbacks. -/
noncomputable section
set_option maxHeartbeats 70000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Scheme IdealSheafData
open OAI.NumberTheory.Transcendence SFT

lemma section_zero {X : Scheme.{0}} [IsReduced X] {L : X.Line} {s : X.Raw}
    (hs : L.Reg s) (h : ∀ x, ¬ IsUnit (s x)) : s = 0 := by
  obtain ⟨I,hi⟩ := exists_ideal_line hs
  have e : I = ⊥ := by
    apply support_eq_top_iff.mp
    apply top_unique
    intro x _
    rw [mem_support_iff_stalk_ne_top,hi,Ne,Ideal.span_singleton_eq_top]
    exact h x
  funext x
  exact Ideal.span_singleton_eq_bot.mp ((hi x).symm.trans (by rw [e,stalk_bot]))

namespace MarkedPolynomial
variable {R : Type} [CommRing R] [IsReduced (Sp R)] {I : Type}
    {X : SNC R} {z : I → (base (Sp R) ⟶ X.U)} {N : ℕ} (m : MarkedPolynomial X z N)

lemma mark_zero (i : I) : (z i ≫ X.j).hom.rawMap m.s = 0 := by
  apply section_zero (X := Sp R) (m.transverse.sr.pull _)
  intro x
  rw [Scheme.Hom.isUnit_rawMap]
  exact m.marks i x

lemma boundary_zero (i : X.Label) : (X.D i).subschemeι.rawMap m.s = 0 := by
  have := (X.snc.stratum_one i (X.D i).ker_subschemeι).smooth
  have := Smooth.isReduced ((X.D i).subschemeι ≫ X.bar.π)
  apply section_zero (m.transverse.sr.pull _)
  intro x
  rw [Scheme.Hom.isUnit_rawMap]
  apply m.boundary
  intro h
  exact (X.range _).mp h i (by rw [← SetLike.mem_coe,← (X.D i).range_subschemeι];exact ⟨x,rfl⟩)

end MarkedPolynomial
end JSP1045.Prym
#print axioms JSP1045.Prym.MarkedPolynomial.mark_zero
#print axioms JSP1045.Prym.MarkedPolynomial.boundary_zero
