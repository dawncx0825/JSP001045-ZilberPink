import JSP1045.PrymGraphSurvival
import JSP1045.PrymDivCentralCart
import JSP1045.PrymNearMoved

/-! Restriction of a graph class from the compact split cover to a
punctured split cover. The two surviving nodes only have to belong
to the same path component of the open normalization. -/
noncomputable section
set_option maxHeartbeats 440000
namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Function Set
open OAI.NumberTheory.Transcendence Betti Cell

variable {S : Scheme.{0}} {X Y : SFT S} {L : Y.X.Line} {a : Y.X.Raw}
    (D : DoubleCover L (a^2)) (ha : L.Reg a) (i : X ⟶ Y)
    (E : DoubleCover (i.hom.lineMap L) ((i.hom.rawMap a)^2))
    {j : total (X := X) E (ha.pull i.hom) ⟶ total (X := Y) D ha}
    (h : Over D ha i.hom E j.hom) (s : S.pt ℂ)

include h in
theorem open_survival [DiscreteTopology ((nodes (X := Y) D ha).pt s)]
    {x y : (nodes (X := X) E (ha.pull i.hom)).pt s}
    (ne : i.an s ((glue E (ha.pull i.hom)).an s x) ≠ i.an s ((glue E (ha.pull i.hom)).an s y))
    (p : Path ((glue E (ha.pull i.hom)).an s x) ((glue E (ha.pull i.hom)).an s y)) :
    ∃ (z : (pair (glue D ha)).HB s ℚ 1) (w : (pair (glue E (ha.pull i.hom))).HB s ℚ 1),
      forgetB s ℚ 1 (glue D ha) z = 0 ∧ forgetB s ℚ 1 (glue E (ha.pull i.hom)) w = 0 ∧
      w ≠ 0 ∧ pullH ℚ (j.an s) 1 (into D ha s z) = into E (ha.pull i.hom) s w := by
  let he := ha.pull i.hom
  have eq : (node E he ≫ i.hom) ≫ bottom D ha = (node E he ≫ i.hom) ≫ top D ha := by
    erw [Category.assoc,← h.minus,← Category.assoc,(square E he).w,Category.assoc,
      h.plus,Category.assoc]
  let b := (square D ha).lift _ _ eq
  have eb : b ≫ node D ha = node E he ≫ i.hom := (square D ha).lift_fst ..
  let k : nodes (X := X) E he ⟶ nodes (X := Y) D ha :=
    ⟨b,by change b ≫ node D ha ≫ Y.π = node E he ≫ X.π
          rw [← Category.assoc,eb,Category.assoc,i.over]⟩
  have wk : k ≫ glue D ha = glue E he ≫ i := by apply SFT.Hom.ext';exact eb
  have nk : k.an s x ≠ k.an s y := by
    intro e
    apply ne
    have h := congrArg ((glue D ha).an s) e
    have sf := SFT.Hom.anSquare s wk
    exact (DFunLike.congr_fun sf x).trans (h.trans (DFunLike.congr_fun sf.symm y))
  obtain ⟨z,hz,hw,nw⟩ := surviving wk s nk p
  refine ⟨z,_,hz,hw,nw,?_⟩
  have bl : i ≫ left D ha = left E he ≫ j := by apply SFT.Hom.ext';exact h.minus.symm
  have br : i ≫ right D ha = right E he ≫ j := by apply SFT.Hom.ext';exact h.plus.symm
  have dd : j ≫ switch D ha = switch E he ≫ j := by apply SFT.Hom.ext';exact h.deck.symm
  unfold into
  rw [LinearMap.comp_apply,LinearMap.comp_apply,
    include_natural s (aligned E he) (aligned D ha) wk bl br dd]
  exact (singleB_pullB s ℚ 1 j _).symm

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.open_survival
