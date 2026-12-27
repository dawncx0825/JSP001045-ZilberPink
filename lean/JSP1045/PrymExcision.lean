import JSP1045.PrymAnti
import JSP1045.PrymUnion
import OAI.NumberTheory.Transcendence.Geo.Betti.Scalar

/-! Anti-invariants on the split double cover recover relative Betti
cohomology with respect to the meeting locus of the two sections. -/
noncomputable section
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Function Set
open OAI.NumberTheory.Transcendence Cx
namespace Anti

variable {A B D : Cx} {t l : A ⟶ₖ B} {r : B ⟶ₖ D}

lemma identify (m : IsCart t l r r) (d : A ⟶ₖ A) (p : B ⟶ₖ A)
    (td : t.comp d = l) (ld : l.comp d = t) (dd : d.comp d = Cx.Hom.id A)
    (tp : t.comp p = Cx.Hom.id B) (dp : d.comp p = p)
    (i : ℤ) [Module ℚ (A.H i)] :
    ∃ j : (fiber r).H i →+ A.H i, Injective j ∧
      range j = {x | d.H i x = -x} := by
  let e := m.qiso.equiv i
  refine ⟨(antiMap t d i).comp e.symm.toAddMonoidHom,
    (anti_inj m d p td ld tp i).comp e.symm.injective,?_⟩
  exact (e.symm.surjective.range_comp (antiMap t d i)).trans (anti_range d p dd tp dp i)

end Anti

variable {T : Scheme.{0}} {X Y Z : SFT T}

lemma anti_betti [BettiExcision] (s : T.pt ℂ) (i : ℤ)
    (t l : X ⟶ Y) (r : Z ⟶ X) (d : Y ⟶ Y) (p : Y ⟶ X)
    (h : IsProperExcision t.hom l.hom) (sq : IsPullback r.hom r.hom t.hom l.hom)
    (td : t ≫ d = l) (ld : l ≫ d = t) (dd : d ≫ d = 𝟙 Y)
    (tp : t ≫ p = 𝟙 X) (dp : d ≫ p = p) :
    ∃ j : (fiber (Betti.pull ℚ (r.an s))).H i →+ Betti.cohom ℚ (Y.pt s) i, Injective j ∧
      range j = {x | (Betti.pull ℚ (d.an s)).H i x = -x} := by
  have m := BettiExcision.excision s ℚ t l r r (.inl h) sq
  refine Anti.identify m (Betti.pull ℚ (d.an s)) (Betti.pull ℚ (p.an s)) ?_ ?_ ?_ ?_ ?_ i
  all_goals rw [← Betti.pull_comp,← SFT.comp_an]
  all_goals simp [td,ld,dd,tp,dp]

end JSP1045.Prym
#print axioms JSP1045.Prym.anti_betti
