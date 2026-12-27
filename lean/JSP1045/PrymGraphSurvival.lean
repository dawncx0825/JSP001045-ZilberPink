import JSP1045.PrymPathScalars
import JSP1045.PrymNearInto
import JSP1045.PrymPointFixed

/-! A surviving graph class. Two distinct retained nodes on the same
component suffice. The cohomology class is given by the connecting
map applied to the characteristic function of one of the two nodes. -/
noncomputable section
set_option maxHeartbeats 250000
namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Function Set
open OAI.NumberTheory.Transcendence Betti Cell

variable {S : Scheme.{0}} {X Y D E : SFT S} {u : D ⟶ X} {v : E ⟶ Y}
    {a : D ⟶ E} {b : X ⟶ Y} (w : a ≫ v = u ≫ b) (s : S.pt ℂ)

theorem surviving [DiscreteTopology (E.pt s)] {x y : D.pt s}
    (ne : a.an s x ≠ a.an s y) (p : Path (u.an s x) (u.an s y)) :
    ∃ z : (pair v).HB s ℚ 1, forgetB s ℚ 1 v z = 0 ∧
      let c := pullB s ℚ 1 (pairMap u v a b w) z
      forgetB s ℚ 1 u c = 0 ∧ c ≠ 0 := by
  classical
  let f : E.pt s → ℚ := fun i => if i = a.an s y then 1 else 0
  obtain ⟨q,hq⟩ := exists_value f (fun i j h => congrArg f
    ((isPreconnected_range h.some.continuous).subsingleton ⟨0,h.some.source⟩ ⟨1,h.some.target⟩))
  let z := (pairB s ℚ 1 v).symm (δH ℚ (v.an s) (zero_add 1) q)
  have e : pairB s ℚ 1 v z = δH ℚ (v.an s) (zero_add 1) q :=
    LinearEquiv.apply_symm_apply _ _
  have zero : forgetB s ℚ 1 v z = 0 := by
    apply (singleB s ℚ 1 Y).injective
    rw [forgetB,← πH_pairB,e,πH_δH,map_zero]
  refine ⟨z,zero,?_⟩
  dsimp only
  refine ⟨by rw [forgetB_pairMap,zero,map_zero],?_⟩
  intro eq
  have h := congrArg (fun r => relValue (u.an s) p (pairB s ℚ 1 u r)) eq
  change relValue (u.an s) p (pairB s ℚ 1 u (pullB s ℚ 1 (pairMap u v a b w) z)) =
    relValue (u.an s) p (pairB s ℚ 1 u 0) at h
  rw [pairB_pullB,e,relPullH_δH,δH_apply,relValue_δ,pullH_apply,value_pull,value_pull,
    hq,hq,map_zero,map_zero] at h
  simp [f,ne] at h

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.surviving

namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Function Set
open OAI.NumberTheory.Transcendence Betti Cell

variable {S : Scheme.{0}} {X Y X' Y' D D' : SFT S}
    {t l : X ⟶ Y} {r : D ⟶ X} {t' l' : X' ⟶ Y'} {r' : D' ⟶ X'}
    {i : X ⟶ X'} {j : Y ⟶ Y'} {k : D ⟶ D'} {d : Y ⟶ Y} {d' : Y' ⟶ Y'}
    (s : S.pt ℂ)

theorem include_natural (w : r ≫ t = r ≫ l) (w' : r' ≫ t' = r' ≫ l')
    (a : k ≫ r' = r ≫ i) (b : i ≫ t' = t ≫ j) (c : i ≫ l' = l ≫ j)
    (u : j ≫ d' = d ≫ j)
    (m : Bijective (pullB s ℚ 1 (cross w))) (m' : Bijective (pullB s ℚ 1 (cross w')))
    (x : (pair r').HB s ℚ 1) :
    includePair w d s m (pullB s ℚ 1 (pairMap r r' k i a) x) =
      pullB s ℚ 1 (singleMap j) (includePair w' d' s m' x) := by
  have eq : pairMap r r' k i a ≫ cross w' = cross w ≫ pairMap t t' i j b := by
    simp only [cross,pairMap,coneMap_comp,← singleMap_comp,a,c]
  obtain ⟨y,rfl⟩ := m'.2 x
  rw [includePair_pull,← pullS_comp_apply,eq,pullS_comp_apply,includePair_pull]
  change forgetB s ℚ 1 t (pullB s ℚ 1 (pairMap t t' i j b) y) -
    pullB s ℚ 1 (singleMap d) (forgetB s ℚ 1 t (pullB s ℚ 1 (pairMap t t' i j b) y)) =
    pullB s ℚ 1 (singleMap j)
      (forgetB s ℚ 1 t' y - pullB s ℚ 1 (singleMap d') (forgetB s ℚ 1 t' y))
  have comm (v : (single Y').HB s ℚ 1) :
      pullB s ℚ 1 (singleMap d) (pullB s ℚ 1 (singleMap j) v) =
      pullB s ℚ 1 (singleMap j) (pullB s ℚ 1 (singleMap d') v) := by
    rw [← pullS_comp_apply,← pullS_comp_apply,← singleMap_comp,← singleMap_comp,u]
  rw [forgetB_pairMap,map_sub,comm]

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.include_natural
