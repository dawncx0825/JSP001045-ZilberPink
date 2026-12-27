import JSP1045.PrymGraphOpen
import JSP1045.PrymFilNodeClass

/-! A prescribed rational function on the compact nodes gives a
nonzero open relative class if it separates two retained nodes. -/
noncomputable section
set_option maxHeartbeats 320000
namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Function Set
open OAI.NumberTheory.Transcendence Betti Cell

variable {S : Scheme.{0}} {X Y : SFT S} {L : Y.X.Line} {a : Y.X.Raw}
    (D : DoubleCover L (a^2)) (ha : L.Reg a) (i : X ⟶ Y)
    (E : DoubleCover (i.hom.lineMap L) ((i.hom.rawMap a)^2))
    {j : total (X := X) E (ha.pull i.hom) ⟶ total (X := Y) D ha}
    (h : Over D ha i.hom E j.hom) (s : S.pt ℂ)

include h in
theorem retained_node [DiscreteTopology ((nodes (X := Y) D ha).pt s)]
    {x y : (nodes (X := X) E (ha.pull i.hom)).pt s}
    (χ : (nodes (X := Y) D ha).pt s → ℚ)
    (diff : ∀ u v, (glue D ha).an s u = i.an s ((glue E (ha.pull i.hom)).an s x) →
      (glue D ha).an s v = i.an s ((glue E (ha.pull i.hom)).an s y) → χ v ≠ χ u)
    (p : Path ((glue E (ha.pull i.hom)).an s x) ((glue E (ha.pull i.hom)).an s y)) :
    let z := nodeClass D ha s χ
    z ≠ 0 ∧ forgetB s ℚ 1 (glue D ha) z = 0 ∧
      ∃ w : (pair (glue E (ha.pull i.hom))).HB s ℚ 1,
        forgetB s ℚ 1 (glue E (ha.pull i.hom)) w = 0 ∧ w ≠ 0 ∧
          pullH ℚ (j.an s) 1 (into D ha s z) = into E (ha.pull i.hom) s w := by
  intro z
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
  let w := pullB s ℚ 1 (pairMap _ _ k i wk) z
  have ne : χ (k.an s y) ≠ χ (k.an s x) := by
    have sf := SFT.Hom.anSquare s wk
    exact diff _ _ (DFunLike.congr_fun sf.symm x) (DFunLike.congr_fun sf.symm y)
  have nz : w ≠ 0 := by
    intro eq
    have q := congrArg (fun r => relValue ((glue E he).an s) p (pairB s ℚ 1 (glue E he) r)) eq
    dsimp only [w,z,nodeClass] at q
    rw [pairB_pullB,LinearEquiv.apply_symm_apply,map_zero,map_zero] at q
    have sf := SFT.Hom.anSquare s wk
    let p' : Path ((glue D ha).an s (k.an s x)) ((glue D ha).an s (k.an s y)) :=
      (p.map (i.an s).continuous).cast (DFunLike.congr_fun sf.symm x)
        (DFunLike.congr_fun sf.symm y)
    rw [relPullH_apply,relValue_pull _ _ _ _ _ p p' (fun _ => rfl),
      PathShear.boundary_value] at q
    exact ne (sub_eq_zero.mp q)
  have hz := node_forget D ha s χ
  refine ⟨fun q => nz (by unfold w;rw [q,map_zero]),hz,w,?_,nz,?_⟩
  · unfold w
    rw [forgetB_pairMap,show forgetB s ℚ 1 (glue D ha) z = 0 from hz,map_zero]
  unfold w
  have bl : i ≫ left D ha = left E he ≫ j := by apply SFT.Hom.ext';exact h.minus.symm
  have br : i ≫ right D ha = right E he ≫ j := by apply SFT.Hom.ext';exact h.plus.symm
  have dd : j ≫ switch D ha = switch E he ≫ j := by apply SFT.Hom.ext';exact h.deck.symm
  unfold into
  rw [LinearMap.comp_apply,LinearMap.comp_apply,
    include_natural s (aligned E he) (aligned D ha) wk bl br dd]
  exact (singleB_pullB s ℚ 1 j _).symm

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.retained_node
