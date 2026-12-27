import JSP1045.PrymUnion
import JSP1045.PrymDiscrete

/-! Identify the scheme of intersections with the open part of a
relative étale divisor, without passing to reduced structures. -/
noncomputable section
namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Limits Scheme IdealSheafData
open OAI.NumberTheory.Transcendence

variable {X U : Scheme.{0}} {s : X.Raw} {I : X.IdealSheafData}

lemma lift_zero (e : ∀ x, I.stalk x = Ideal.span {s x}) {Z : Scheme.{0}}
    (a : Z ⟶ X) (eq : a.rawMap s = 0) : ∃ f, f ≫ I.subschemeι = a := by
  have le : I.subschemeι.ker ≤ a.ker := by
    rw [I.ker_subschemeι,a.le_ker_iff_stalk]
    intro y
    rw [e,Ideal.span_singleton_le_iff_mem]
    exact congrFun eq y
  exact ⟨_,IsClosedImmersion.lift_fac I.subschemeι a le⟩

lemma zero_raw (e : ∀ x, I.stalk x = Ideal.span {s x}) : I.subschemeι.rawMap s = 0 := by
  funext x
  have h : s (I.subschemeι x) ∈ RingHom.ker (I.subschemeι.mapOs x) := by
    rw [ker_mapOs_subschemeι,e]
    exact Ideal.subset_span rfl
  exact h

set_option maxHeartbeats 520000 in
theorem cart_zero {L : X.Line} (hs : L.Reg s) (j : U ⟶ X)
    (D : DoubleCover (j.lineMap L) ((j.rawMap s)^2))
    (two : IsUnit (2 : (meet D (hs.pull j)).Raw))
    (e : ∀ x, I.stalk x = Ideal.span {s x}) :
    ∃ f, IsPullback f (node D (hs.pull j)) I.subschemeι j := by
  let n := node D (hs.pull j)
  have hn : (n ≫ j).rawMap s = 0 := by
    rw [Scheme.Hom.comp_rawMap]
    exact (agree D n (hs.pull j) two).mp (square D (hs.pull j)).w
  obtain ⟨f,hf⟩ := lift_zero e _ hn
  let a := pullback.fst I.subschemeι j
  let b := pullback.snd I.subschemeι j
  have hb : b.rawMap (j.rawMap s) = 0 := by
    change (b.rawMap.comp j.rawMap) s = 0
    rw [← Scheme.Hom.comp_rawMap,← pullback.condition,Scheme.Hom.comp_rawMap,
      RingHom.comp_apply,zero_raw e,map_zero]
  have w : b ≫ bottom D (hs.pull j) = b ≫ top D (hs.pull j) := by
    apply D.universal.unique
    · simp
    · simp [Scheme.Hom.comp_rawMap,hb]
  let g := pullback.lift _ _ w
  let h := pullback.lift _ _ hf
  have hg : h ≫ b = n := pullback.lift_snd ..
  have eg : g ≫ n = b := pullback.lift_fst ..
  have := (excision D (hs.pull j)).closed
  have : IsClosedImmersion n :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) (square D (hs.pull j)) inferInstance
  let i : meet D (hs.pull j) ≅ pullback I.subschemeι j :=
    ⟨h,g,by rw [← cancel_mono n,Category.assoc,eg,hg,Category.id_comp],
      by rw [← cancel_mono b,Category.assoc,hg,eg,Category.id_comp]⟩
  exact ⟨f,IsPullback.of_iso_pullback ⟨hf⟩ i (pullback.lift_fst ..) hg⟩

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.cart_zero
