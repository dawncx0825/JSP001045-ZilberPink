import JSP1045.PrymNearRelative

/-! Compatibility with transport along arbitrary paths in the base. -/
noncomputable section
namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory CategoryTheory.Functor Function Set
open OAI.NumberTheory.Transcendence Betti Cell
open scoped unitInterval

variable {T : Scheme.{0}} {X Y Z : SFT T} {t l : X ⟶ Y} {r : Z ⟶ X}
  (w : r ≫ t = r ≫ l) (d : Y ⟶ Y)
  {B : Type} [TopologicalSpace B] {s : C(B,T.pt ℂ)} {u v : B}
  (a : (pair r).Stiff (SFT.anOver T) s) (b : (pair t).Stiff (SFT.anOver T) s)
  (c : (single Y).Stiff (SFT.anOver T) s)

lemma pull_tr {P Q : Cell (SFT T)}
    (h : P.Stiff (SFT.anOver T) s) (k : Q.Stiff (SFT.anOver T) s)
    (p : Path.Homotopic.Quotient u v) (f : P ⟶ Q) (x : Q.HB (s u) ℚ 1) :
    pullB (s v) ℚ 1 f (k.tr ℚ 1 p x) = h.tr ℚ 1 p (pullB (s u) ℚ 1 f x) :=
  h.pullS_tr ℚ 1 k p f x

include b in
lemma includePair_tr (p : Path.Homotopic.Quotient u v)
    (hu : Bijective (pullB (s u) ℚ 1 (cross w))) (hv : Bijective (pullB (s v) ℚ 1 (cross w)))
    (x : (pair r).HB (s u) ℚ 1) :
    includePair w d (s v) hv (a.tr ℚ 1 p x) = c.tr ℚ 1 p (includePair w d (s u) hu x) := by
  obtain ⟨y,rfl⟩ := hu.2 x
  rw [← pull_tr a b p,includePair_pull,includePair_pull]
  unfold skew
  simp only [LinearMap.sub_apply,LinearMap.comp_apply,_root_.map_sub]
  rw [pull_tr c b p,pull_tr c c p]

lemma probe_single (p : Path u v) (x : (single Y).HB (s u) ℚ 1) :
    let j := s.comp p.toContinuousMap
    ∃ z : cohom ℚ (((SFT.anOver T) ⋙ SpaceOver.probe j).obj Y) 1,
      pullH ℚ ((SpaceOver.ev j 0 (congrArg s p.source)).app ((SFT.anOver T).obj Y)).hom 1 z =
        singleB (s u) ℚ 1 Y x ∧
      pullH ℚ ((SpaceOver.ev j 1 (congrArg s p.target)).app ((SFT.anOver T).obj Y)).hom 1 z =
        singleB (s v) ℚ 1 Y (c.tr ℚ 1 (.mk p) x) := by
  intro j
  obtain ⟨z,l,_⟩ := c.trPath_exists ℚ 1 p x
  refine ⟨singleS (SFT.anOver T ⋙ SpaceOver.probe j) ℚ 1 Y z,?_,?_⟩
  · rw [← l]
    exact (singleS_natS _ ℚ (whiskerLeft (SFT.anOver T) (SpaceOver.ev j 0 (congrArg s p.source))) (A := Y) z).symm
  · rw [← l,Stiff.tr_path]
    exact (singleS_natS _ ℚ (whiskerLeft (SFT.anOver T) (SpaceOver.ev j 1 (congrArg s p.target))) (A := Y) z).symm

include b c in
theorem includePair_probe (p : Path u v)
    (hu : Bijective (pullB (s u) ℚ 1 (cross w))) (hv : Bijective (pullB (s v) ℚ 1 (cross w)))
    (x : (pair r).HB (s u) ℚ 1) :
    let j := s.comp p.toContinuousMap
    ∃ z : cohom ℚ (((SFT.anOver T) ⋙ SpaceOver.probe j).obj Y) 1,
      pullH ℚ ((SpaceOver.ev j 0 (congrArg s p.source)).app ((SFT.anOver T).obj Y)).hom 1 z =
        singleB (s u) ℚ 1 Y (includePair w d (s u) hu x) ∧
      pullH ℚ ((SpaceOver.ev j 1 (congrArg s p.target)).app ((SFT.anOver T).obj Y)).hom 1 z =
        singleB (s v) ℚ 1 Y (includePair w d (s v) hv (a.tr ℚ 1 (.mk p) x)) := by
  intro j
  rw [includePair_tr w d a b c (.mk p) hu hv x]
  exact probe_single c p _

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.includePair_probe
