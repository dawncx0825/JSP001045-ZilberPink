import OAI.NumberTheory.Transcendence.Geo.Betti.RelPath

/-! Relative path evaluation is constant when the path varies continuously
with endpoints moving in the boundary. -/
noncomputable section
namespace JSP1045.PanelGrowth

open scoped unitInterval
open OAI.NumberTheory.Transcendence Betti
attribute [local instance] Betti.contractible_interval

variable {X D A : Type} [TopologicalSpace X] [TopologicalSpace D] [AddCommGroup A]

theorem rel_square (u : C(D,X)) (x y : I → D) (cx : Continuous x) (cy : Continuous y)
    (p : ∀ t, Path (u (x t)) (u (y t))) (cp : Continuous (fun z : I × I => p z.1 z.2))
    (a : relCohom A u 1) : relValue u (p 0) a = relValue u (p 1) a := by
  obtain ⟨c,hc,rfl⟩ := Cx.cl_surj a
  obtain ⟨h,k⟩ := rel_cycle_one_iff.mp hc
  let F := (⟨_,cp⟩ : C(I × I,X))
  obtain ⟨b,hb⟩ := (Cx.exact_iff.mp (cohom_subsingleton_contractible (by decide)) _
    (h.map (pull A F))).exists_d_eq (i := 0) (by decide)
  let v := evalZero b
  have edge {z w} (q : Path z w) (r : I → I × I) (cr : Continuous r)
      (eq : ∀ t, F (r t) = q t) :
      pathEval q (Cx.fiber.fst c) = v (r 1) - v (r 0) := by
    let R : Path (r 0) (r 1) := ⟨⟨r,cr⟩,rfl,rfl⟩
    rw [← pathEval_congr (p := R.map F.continuous) (q := q) eq, ← pathEval_pull, ← hb,pathEval_d]
  have side (z : I → D) (cz : Continuous z) (i : I) (e : ∀ t, p t i = u (z t)) :
      evalZero (relCorrection u c) (z 1) - evalZero (relCorrection u c) (z 0) =
      v (1,i) - v (0,i) := by
    let Q : Path (z 0) (z 1) := ⟨⟨z,cz⟩,rfl,rfl⟩
    rw [← pathEval_d Q (relCorrection u c), ← k,pathEval_pull]
    exact edge _ (fun t => (t,i)) (by fun_prop) e
  have h0 := side x cx 0 (fun t => (p t).source)
  have h1 := side y cy 1 (fun t => (p t).target)
  rw [relValue_cl _ hc,relValue_cl _ hc,edge (p 0) (fun t => (0,t)) (by fun_prop) (fun _ => rfl),
    edge (p 1) (fun t => (1,t)) (by fun_prop) (fun _ => rfl)]
  rw [sub_eq_iff_eq_add.mp h0,sub_eq_iff_eq_add.mp h1]
  abel

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.rel_square
