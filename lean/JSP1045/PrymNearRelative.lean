import JSP1045.PrymRelativeMove
import OAI.NumberTheory.Transcendence.Lefschetz.Stiff

/-! The canonical map for a union of two sheets is a composite of
morphisms of cells, with one inverse furnished by proper excision. -/
noncomputable section
namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Function Set
open OAI.NumberTheory.Transcendence Betti Cell

variable {T : Scheme.{0}} {X Y Z : SFT T} {t l : X ⟶ Y} {r : Z ⟶ X}
  (w : r ≫ t = r ≫ l) (d : Y ⟶ Y) (s : T.pt ℂ)

abbrev cross (w : r ≫ t = r ≫ l) := pairMap r t r l w

lemma cross_bijective (m : Cx.IsCart (pull ℚ (t.an s)) (pull ℚ (l.an s))
    (pull ℚ (r.an s)) (pull ℚ (r.an s))) :
    Bijective (pullB s ℚ 1 (cross w)) := by
  let k := pairB s ℚ 1 r
  let g := pairB s ℚ 1 t
  let j := relPullH ℚ (r.an s) (t.an s) (l.an s) (r.an s) (SFT.Hom.anSquare s w) 1
  have q : Bijective j := m.qiso 1
  have e : k ∘ (pullB s ℚ 1 (cross w)) = j ∘ g :=
    funext (pairB_pullB s ℚ 1 r t r l w)
  rw [← k.bijective.of_comp_iff',e]
  exact q.comp g.bijective

def skew (t : X ⟶ Y) (d : Y ⟶ Y) (s : T.pt ℂ) :
    (pair t).HB s ℚ 1 →ₗ[ℚ] (single Y).HB s ℚ 1 :=
  let j := pullB s ℚ 1 (inCone (singleMap t))
  j - (pullB s ℚ 1 (singleMap d)).comp j

lemma skew_eq (x : (pair t).HB s ℚ 1) :
    singleB s ℚ 1 Y (skew t d s x) =
    Anti.antiMap (pull ℚ (t.an s)) (pull ℚ (d.an s)) 1 (pairB s ℚ 1 t x) := by
  unfold skew
  simp only [LinearMap.sub_apply,LinearMap.comp_apply,map_sub,singleB_pullB,← πH_pairB]
  rfl

def includePair (w : r ≫ t = r ≫ l) (d : Y ⟶ Y) (s : T.pt ℂ)
    (m : Bijective (pullB s ℚ 1 (cross w))) :
    (pair r).HB s ℚ 1 →ₗ[ℚ] (single Y).HB s ℚ 1 :=
  (skew t d s).comp (LinearEquiv.ofBijective _ m).symm.toLinearMap

lemma includePair_pull (m : Bijective (pullB s ℚ 1 (cross w))) (x) :
    includePair w d s m (pullB s ℚ 1 (cross w) x) = skew t d s x :=
  congrArg (skew t d s) ((LinearEquiv.ofBijective _ m).symm_apply_apply x)

lemma includePair_spec (p : Y ⟶ X)
    (m : Cx.IsCart (pull ℚ (t.an s)) (pull ℚ (l.an s))
      (pull ℚ (r.an s)) (pull ℚ (r.an s)))
    (td : t ≫ d = l) (ld : l ≫ d = t) (dd : d ≫ d = 𝟙 Y)
    (tp : t ≫ p = 𝟙 X) (dp : d ≫ p = p) :
    let j := (singleB s ℚ 1 Y).toLinearMap.comp (includePair w d s (cross_bijective w s m))
    Injective j ∧ ∀ y, y ∈ range j ↔ pullH ℚ (d.an s) 1 y = -y := by
  let a := pull ℚ (d.an s)
  let b := pull ℚ (p.an s)
  have ta : (pull ℚ (t.an s)).comp a = pull ℚ (l.an s) := by
    unfold a; rw [← Betti.pull_comp,← SFT.comp_an,td]
  have la : (pull ℚ (l.an s)).comp a = pull ℚ (t.an s) := by
    unfold a; rw [← Betti.pull_comp,← SFT.comp_an,ld]
  have aa : a.comp a = Cx.Hom.id _ := by
    unfold a; rw [← Betti.pull_comp,← SFT.comp_an,dd]; simp
  have tb : (pull ℚ (t.an s)).comp b = Cx.Hom.id _ := by
    unfold b; rw [← Betti.pull_comp,← SFT.comp_an,tp]; simp
  have ab : a.comp b = b := by
    unfold a b; rw [← Betti.pull_comp,← SFT.comp_an,dp]
  let f := (LinearEquiv.ofBijective _ (cross_bijective w s m)).symm.trans (pairB s ℚ 1 t)
  intro j
  have eq : ⇑j = Anti.antiMap (pull ℚ (t.an s)) a 1 ∘ f :=
    funext fun x => skew_eq (t := t) d s ((LinearEquiv.ofBijective _ (cross_bijective w s m)).symm x)
  rw [eq,f.surjective.range_comp,Anti.anti_range a b aa tb ab]
  exact ⟨(Anti.anti_inj m a b ta la tb 1).comp f.injective,fun _ => Iff.rfl⟩

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.includePair_spec
