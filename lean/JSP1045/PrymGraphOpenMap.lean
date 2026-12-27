import JSP1045.PrymGraphRestrict
import JSP1045.PrymGraphPortion

/-! The restriction on relative classes respects the open and compact
normalizations and is onto on the kernels of the forgetful maps. -/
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
theorem open_restriction [DiscreteTopology ((nodes (X := Y) D ha).pt s)]
    [IsOpenImmersion i.hom] :
    ∃ l : (pair (glue D ha)).HB s ℚ 1 →ₗ[ℚ] (pair (glue E (ha.pull i.hom))).HB s ℚ 1,
      (LinearMap.ker (forgetB s ℚ 1 (glue D ha))).map l =
        LinearMap.ker (forgetB s ℚ 1 (glue E (ha.pull i.hom))) ∧
      ∀ z, pullH ℚ (j.an s) 1 (into D ha s z) = into E (ha.pull i.hom) s (l z) := by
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
  have := (excision E he).closed
  have : IsClosedImmersion (node E he) :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) (square E he) inferInstance
  have inj : Function.Injective (k.an s) := by
    intro x y e
    have t := congrArg ((glue D ha).an s) e
    have sf := SFT.Hom.anSquare s wk
    have hx : i.an s ((glue E he).an s x) = i.an s ((glue E he).an s y) :=
      (DFunLike.congr_fun sf x).trans (t.trans (DFunLike.congr_fun sf.symm y))
    exact Subtype.ext ((node E he).pt_injective (i.hom.pt_injective (congrArg Subtype.val hx)))
  refine ⟨pullB s ℚ 1 (pairMap _ _ k i wk),?_,fun z => ?_⟩
  · apply le_antisymm
    · rintro _ ⟨v,hv,rfl⟩
      rw [LinearMap.mem_ker,forgetB_pairMap,show forgetB s ℚ 1 (glue D ha) v = 0 from hv,map_zero]
    exact fun x hx => graph_restrict wk s inj x hx
  have bl : i ≫ left D ha = left E he ≫ j := by apply SFT.Hom.ext';exact h.minus.symm
  have br : i ≫ right D ha = right E he ≫ j := by apply SFT.Hom.ext';exact h.plus.symm
  have dd : j ≫ switch D ha = switch E he ≫ j := by apply SFT.Hom.ext';exact h.deck.symm
  unfold into
  rw [LinearMap.comp_apply,LinearMap.comp_apply,
    include_natural s (aligned E he) (aligned D ha) wk bl br dd]
  exact (singleB_pullB s ℚ 1 j _).symm


end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.open_restriction
