import OAI.NumberTheory.Transcendence.MixedTate.Cell.CohOps
import OAI.NumberTheory.Transcendence.Geo.Topos.GodColumns
import OAI.NumberTheory.Transcendence.Geo.Topos.GodExcision

/-! Solve a two-open difference problem at the lowest degree,
by the exact sequence of the Godement complex. -/
noncomputable section
set_option maxHeartbeats 290000
namespace JSP1045.Prym.Graph
open OAI.NumberTheory.Transcendence
attribute [local irreducible] Cx.Hom.H
variable {S : Site} {A : CxSh S} {W U V X : Sh S}

theorem open_split (a : W.Hom U) (b : W.Hom V) (i : U.Hom X) (j : V.Hom X)
    (sq : ∀ p, Excises (a p) (b p) (i p) (j p))
    (ge : A.IsGE 1) (van : Subsingleton ((A.cochains X).H 2))
    (w : (A.sectionCx W).E 1) (hw : (A.sectionCx W).Cycle w) :
    ∃ u : (A.sectionCx U).E 1, ∃ v : (A.sectionCx V).E 1,
      (A.sectionCx U).Cycle u ∧ (A.sectionCx V).Cycle v ∧
      (A.res a).f 1 u - (A.res b).f 1 v = w := by
  obtain ⟨t,ht⟩ := Cx.surj_of_exact_zero
    ((A.shortExact_excision a b i j sq).les.right (show (1 : ℤ) + 1 = 2 from rfl)) van
    ((A.intoCochains W).H 1 ((A.sectionCx W).cl w))
  rw [Cx.MV.diff_H] at ht
  obtain ⟨x,hx⟩ := (CxSh.intoCochains_bijective_H ge U).2 ((Cx.prod.π₁ _ _).H 1 t)
  obtain ⟨y,hy⟩ := (CxSh.intoCochains_bijective_H ge V).2 ((Cx.prod.π₂ _ _).H 1 t)
  rw [← hx,← hy] at ht
  obtain ⟨u,hu,rfl⟩ := Cx.cl_surj x
  obtain ⟨v,hv,rfl⟩ := Cx.cl_surj y
  refine ⟨u,v,hu,hv,?_⟩
  have e : (A.sectionCx W).cl ((A.res a).f 1 u - (A.res b).f 1 v) =
      (A.sectionCx W).cl w := by
    apply (CxSh.intoCochains_bijective_H ge W).1
    rw [Cx.cl_sub (hu.map _) (hv.map _),map_sub,← Cx.Hom.H_cl _ hu,← Cx.Hom.H_cl _ hv]
    rw [← Cx.square_H_apply (A.intoCochains_res a),← Cx.square_H_apply (A.intoCochains_res b)]
    exact ht
  obtain ⟨z,hz⟩ := ((Cx.cl_eq_cl ((hu.map _).sub (hv.map _)) hw).mp e).exists_d_eq
    (show (0 : ℤ) + 1 = 1 from rfl)
  have : Subsingleton ((A.sectionCx W).E 0) := ge.sectionCx W 0 (by decide)
  rw [Subsingleton.elim z 0,map_zero] at hz
  exact sub_eq_zero.mp hz.symm

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.open_split
