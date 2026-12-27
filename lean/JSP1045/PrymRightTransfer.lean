import JSP1045.PrymNormalizeGraph
import JSP1045.PrymNearMoved
import JSP1045.PrymNearSheets

/-! The graph subspaces are compatible as soon as one normalization
component is preserved. No topological isomorphism between the
presentations of the node schemes has to be chosen. -/
noncomputable section
set_option maxHeartbeats 360000
namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Function Set
open OAI.NumberTheory.Transcendence Betti Cell

variable {R S : Scheme.{0}} {X : SFT R} {Y : SFT S}
    {L : Y.X.Line} {s : Y.X.Raw} {A : X.X.Line} {a : X.X.Raw}
    (D : DoubleCover L (s^2)) (hs : L.Reg s) (y : S.pt ℂ)
    (E : DoubleCover A (a^2)) (ha : A.Reg a) (x : R.pt ℂ)
    {Z : Type} [TopologicalSpace Z]
    (h : (total D hs).pt y ≃ₜ Z) (g : (total E ha).pt x ≃ₜ Z)
    (d : C(Z,Z)) (hd : ∀ z, h ((switch D hs).an y z) = d (h z))
    (hg : ∀ z, g ((switch E ha).an x z) = d (g z))
    (rightward : ∀ z, h.symm (g ((right E ha).an x z)) ∈ range ((right D hs).an y))

lemma right_project (t : (total D hs).pt y) (r : t ∈ range ((right D hs).an y)) :
    (right D hs).an y ((proj D hs).an y t) = t := by
  obtain ⟨v,rfl⟩ := r
  apply congrArg ((right D hs).an y)
  apply Subtype.ext
  change D.p.pt ((top D hs).pt v.val) = v.val
  rw [← Scheme.pt.pt_comp,top_p,Scheme.pt.pt_id]

include hd hg rightward in
theorem transfer_graph (v : (pair (glue D hs)).HB y ℚ 1)
    (zero : forgetB _ ℚ 1 (glue D hs) v = 0) :
    ∃ w : (pair (glue E ha)).HB x ℚ 1, forgetB _ ℚ 1 (glue E ha) w = 0 ∧
      moved E ha x g w = moved D hs y h v := by
  have a := (moved_spec D hs y h d hd).2 (moved D hs y h v) |>.mp ⟨v,rfl⟩
  obtain ⟨w,eq⟩ := ((moved_spec E ha x g d hg).2 _).mpr a
  refine ⟨w,?_,eq⟩
  let i := ((⟨g,g.continuous⟩ : C(_, _))).comp ((right E ha).an x)
  let j := (fromView h).comp i
  let k := ((proj D hs).an y).comp j
  have ik : (fromView g).comp i = (right E ha).an x :=
    ContinuousMap.ext fun z => g.symm_apply_apply _
  have rk : ((right D hs).an y).comp k = j :=
    ContinuousMap.ext fun z => right_project D hs y _ (rightward z)
  have e : pullH ℚ i 1 (moved E ha x g w) = pullH ℚ i 1 (moved D hs y h v) :=
    congrArg _ eq
  rw [moved,moved,LinearMap.comp_apply,LinearMap.comp_apply,← pullH_comp_apply,
    ← pullH_comp_apply,ik,show (fromView h).comp i = _ from rk.symm,pullH_comp_apply,
    right_into,right_into,zero,map_zero,map_zero] at e
  exact (singleB x ℚ 1 X).injective (e.trans (map_zero _).symm)

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.transfer_graph
