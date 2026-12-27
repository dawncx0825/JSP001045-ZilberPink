import JSP1045.PrymGraphSurvival

/-! Every class of weight zero on the open normalization lifts to
one on the compact normalization. Extend its function on the finite
set of nodes before applying the connecting map. -/
noncomputable section
set_option maxHeartbeats 240000
namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Function Set
open OAI.NumberTheory.Transcendence Betti Cell

variable {S : Scheme.{0}} {X Y D E : SFT S} {u : D ⟶ X} {v : E ⟶ Y}
    {a : D ⟶ E} {b : X ⟶ Y} (w : a ≫ v = u ≫ b) (s : S.pt ℂ)

theorem graph_restrict [DiscreteTopology (E.pt s)] (ha : Function.Injective (a.an s))
    (x : (pair u).HB s ℚ 1) (hx : forgetB s ℚ 1 u x = 0) :
    ∃ z : (pair v).HB s ℚ 1, forgetB s ℚ 1 v z = 0 ∧
      pullB s ℚ 1 (pairMap u v a b w) z = x := by
  have e : πH ℚ (u.an s) 1 (pairB s ℚ 1 u x) = 0 := by
    unfold forgetB at hx
    rw [πH_pairB,hx,map_zero]
  obtain ⟨y,hy⟩ := (exact_δH_πH ℚ (u.an s) (zero_add 1) _).mp e
  let f := Function.extend (a.an s) (fun i => value i y) (fun _ => 0)
  obtain ⟨q,hq⟩ := exists_value f (fun i j h => congrArg f
    ((isPreconnected_range h.some.continuous).subsingleton ⟨0,h.some.source⟩ ⟨1,h.some.target⟩))
  have eq : pullH ℚ (a.an s) 0 q = y := by
    apply value_ext
    intro i
    rw [pullH_apply,value_pull,hq]
    exact ha.extend_apply _ _ i
  let z := (pairB s ℚ 1 v).symm (δH ℚ (v.an s) (zero_add 1) q)
  have hz : pairB s ℚ 1 v z = δH ℚ (v.an s) (zero_add 1) q :=
    LinearEquiv.apply_symm_apply _ _
  refine ⟨z,?_,?_⟩
  · apply (singleB s ℚ 1 Y).injective
    rw [forgetB,← πH_pairB,hz,πH_δH,map_zero]
  apply (pairB s ℚ 1 u).injective
  rw [pairB_pullB,hz,relPullH_δH,eq,hy]

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.graph_restrict
