import JSP1045.PrymVanCochain

/-! Degree-one descent for an involution, allowing fixed points. A
contractible neighborhood at one point gives a potential on both sheets.
At ramification points we average the two choices. -/
noncomputable section
namespace JSP1045.Prym.Vanishing
open OAI.NumberTheory.Transcendence Betti Analytic
open Set Function Filter Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

structure OrbitPair (q : C(Y,X)) (d : C(Y,Y)) : Prop where
  surj : Surjective q
  closed : IsClosedMap q
  base : ∀ z, q (d z) = q z
  sq : ∀ z, d (d z) = z
  orbit : ∀ a b, q a = q b → a = b ∨ a = d b

lemma contractible_primitive {c : (cochain ℚ Y).E 1} (hc : (cochain ℚ Y).Cycle c)
    (V : Set Y) [ContractibleSpace V] :
    ∃ f : Y → ℚ, ∀ ⦃a b⦄ (p : Path a b), range p ⊆ V → pathEval p c = f b - f a := by
  classical
  obtain ⟨b,hb⟩ := (Cx.exact_iff.mp (cohom_subsingleton_contractible (by decide)) _
      (hc.map (pull ℚ (subVal V)))).exists_d_eq (i := 0) (by decide)
  refine ⟨fun y => if h : y ∈ V then evalZero b ⟨y,h⟩ else 0,?_⟩
  intro x y p hp
  let r : Path (⟨x,hp p.source_mem_range⟩ : V) ⟨y,hp p.target_mem_range⟩ :=
    ⟨⟨fun t => ⟨p t,hp (mem_range_self _)⟩,p.continuous.subtype_mk _⟩,
      Subtype.ext p.source,Subtype.ext p.target⟩
  dsimp only
  rw [dite_eq_left (hp p.target_mem_range),dite_eq_left (hp p.source_mem_range),
    ← pathEval_d r b,hb,pathEval_pull]
  rfl

omit [TopologicalSpace X] [TopologicalSpace Y] in
lemma factor_set {f : Y → ℚ} {q : Y → X} {V : Set Y}
    (h : ∀ a ∈ V, ∀ b ∈ V, q a = q b → f a = f b) :
    ∃ g : X → ℚ, ∀ a ∈ V, g (q a) = f a := by
  classical
  choose z hz ez using fun a : ↥(q '' V) => a.prop
  refine ⟨fun x => if t : x ∈ q '' V then f (z ⟨x,t⟩) else 0,?_⟩
  intro a ha
  dsimp only
  rw [dite_eq_left (mem_image_of_mem q ha)]
  exact h _ (hz _) _ ha (ez _)

namespace OrbitPair
variable {q : C(Y,X)} {d : C(Y,Y)} (P : OrbitPair q d)
include P

lemma saturated (V : Set Y) : q ⁻¹' (q '' V) = V ∪ d ⁻¹' V := by
  ext y
  constructor
  · rintro ⟨z,m,e⟩
    rcases P.orbit z y e with rfl | e
    · exact Or.inl m
    · exact Or.inr (show d y ∈ V from e ▸ m)
  · rintro (h|h)
    · exact mem_image_of_mem _ h
    · exact ⟨d y,h,P.base y⟩

lemma opened : IsOpenMap q := by
  intro V h
  rw [← (P.closed.isQuotientMap q.continuous P.surj).isOpen_preimage,P.saturated]
  exact h.union (h.preimage d.continuous)

lemma local_potential [T2Space Y] [StronglyLocallyContractibleSpace Y]
    {c : (cochain ℚ Y).E 1} (hc : (cochain ℚ Y).Cycle c) (hd : (pull ℚ d).f 1 c = c)
    (x : X) : ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ g, Potential q c U g := by
  obtain ⟨y,rfl⟩ := P.surj x
  obtain ⟨K,hk,ck⟩ := (contractible_basis y).ex_mem
  obtain ⟨V,sub,ov,hy⟩ := mem_nhds_iff.mp hk
  obtain ⟨f,hf'⟩ := contractible_primitive hc K
  have hf {a b : Y} (p : Path a b) (hp : range p ⊆ V) : pathEval p c = f b - f a :=
    hf' p (hp.trans sub)
  have he {a b : Y} (p : Path a b) (hp : range p ⊆ d ⁻¹' V) :
      pathEval p c = f (d b) - f (d a) := by
    rw [← hd, pathEval_pull]
    exact hf _ (range_subset_iff.mpr fun t => hp (mem_range_self t))
  by_cases k : y = d y
  · let W := V ∩ d ⁻¹' V
    let v := fun z => (f z + f (d z)) / 2
    have o := ov.inter (ov.preimage d.continuous)
    have m : y ∈ W := ⟨hy,show d y ∈ V by rwa [← k]⟩
    obtain ⟨g,hg⟩ := factor_set (V := W) (q := q) (f := v) (by
      intro a _ b _ e
      rcases P.orbit a b e with rfl | rfl
      · rfl
      · simp [v,P.sq,add_comm])
    refine ⟨q '' W,P.opened _ o,mem_image_of_mem q m,g,?_⟩
    intro a b p hp
    rw [P.saturated] at hp
    have sub : range p ⊆ W := hp.trans (union_subset Subset.rfl (by
      intro z h
      exact ⟨by simpa only [P.sq] using (show d (d z) ∈ V from h.2),h.1⟩))
    rw [hg b (sub p.target_mem_range),hg a (sub p.source_mem_range)]
    unfold v
    linarith [hf p (sub.trans inter_subset_left),he p (sub.trans inter_subset_right)]
  · obtain ⟨A,B,oa,ob,ay,by',dis⟩ := t2_separation k
    let W := V ∩ (A ∩ d ⁻¹' B)
    have o : IsOpen W := ov.inter (oa.inter (ob.preimage d.continuous))
    have m : y ∈ W := ⟨hy,ay,by'⟩
    have dj : Disjoint W (d ⁻¹' W) := disjoint_left.mpr fun _ a b =>
      disjoint_left.mp dis b.2.1 a.2.2
    obtain ⟨g,hg⟩ := factor_set (V := W) (q := q) (f := f) (by
      intro a ha b hb e
      rcases P.orbit a b e with rfl | rfl
      · rfl
      · exact (disjoint_left.mp dj hb ha).elim)
    refine ⟨q '' W,P.opened _ o,mem_image_of_mem q m,g,?_⟩
    intro a b p hp
    rw [P.saturated] at hp
    rcases (isPreconnected_range p.continuous).subset_or_subset o (o.preimage d.continuous) dj hp
      with h|h
    · rw [hg b (h p.target_mem_range),hg a (h p.source_mem_range)]
      exact hf p (h.trans inter_subset_left)
    · rw [← P.base a,← P.base b,hg (d b) (h p.target_mem_range),hg (d a) (h p.source_mem_range)]
      exact he p (h.trans (preimage_mono inter_subset_left))

theorem invariant [T2Space Y] [StronglyLocallyContractibleSpace Y]
    (a : cohom ℚ Y 1) : pullH ℚ d 1 a = a ↔ a ∈ range (pullH ℚ q 1) := by
  constructor
  · intro e
    obtain ⟨c,hc,rfl⟩ := Cx.cl_surj a
    let u := (pull ℚ d).f 1 c
    have hu : (cochain ℚ Y).Cycle u := hc.map _
    have h : (pull ℚ d).f 1 (u+c) = u+c := by
      rw [map_add,add_comm]
      congr 1
      apply pathEval_ext
      intro x y p
      unfold u
      rw [pathEval_pull,pathEval_pull,pathEval_congr
        (q := p) (p := (p.map d.continuous).map d.continuous) (fun t => P.sq (p t))]
    obtain ⟨b,hb⟩ := potential_descend q P.opened P.surj (hu.add hc)
      (P.local_potential (hu.add hc) h)
    rw [pullH_apply,Cx.Hom.H_cl _ hc] at e
    rw [Cx.cl_add hu hc,show (cochain ℚ Y).cl u = _ from e] at hb
    refine ⟨(2:ℚ)⁻¹ • b,?_⟩
    rw [map_smul,hb,← two_smul ℚ,inv_smul_smul₀ (by norm_num)]
  · rintro ⟨b,rfl⟩
    rw [← pullH_comp_apply,show q.comp d = q from ContinuousMap.ext P.base]

theorem injective [LocallyPathConnectedSpace Y] [StronglyLocallyContractibleSpace X] :
    Injective (pullH ℚ q 1) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro a e
  obtain ⟨c,hc,rfl⟩ := Cx.cl_surj a
  rw [pullH_apply,Cx.Hom.H_cl _ hc,Cx.cl_eq_zero (hc.map _)] at e
  obtain ⟨b,hb⟩ := e.exists_d_eq (show (0:ℤ)+1 = 1 from rfl)
  let f := fun z => (evalZero b z + evalZero b (d z)) / 2
  obtain ⟨g,hg⟩ := factor_set (V := univ) (q := q) (f := f) (by
    intro a _ b _ e
    rcases P.orbit a b e with rfl | rfl
    · rfl
    · simp [f,P.sq,add_comm])
  have pot : Potential q ((pull ℚ q).f 1 c) univ g := by
    intro a z p _
    rw [hg _ trivial,hg _ trivial]
    have e : pathEval p ((pull ℚ q).f 1 c) = pathEval (p.map d.continuous) ((pull ℚ q).f 1 c) := by
      rw [pathEval_pull,pathEval_pull]
      exact congrArg (fun t => t c) (pathEval_congr fun t => (P.base (p t)).symm)
    rw [← hb,pathEval_d,pathEval_d] at e
    rw [← hb,pathEval_d]
    unfold f
    linarith
  let m := (cochain ℚ X).d (show (0:ℤ)+1 = 1 from rfl) (evalZero.symm g)
  have hr : Test.LocallyZero (X := Test.all X) (c-m) := by
    intro x
    obtain ⟨K,hk,ck⟩ := (contractible_basis x).ex_mem
    obtain ⟨U,sub,o,hu⟩ := mem_nhds_iff.mp hk
    obtain ⟨φ,hφ⟩ := contractible_primitive hc K
    have pφ : Potential q ((pull ℚ q).f 1 c) U φ := by
      intro a z p hp
      rw [pathEval_pull]
      exact hφ _ (range_subset_iff.mpr fun t => sub (hp (mem_range_self t)))
    refine ⟨U,o,hu,(zeroOn_iff ..).mp ?_⟩
    intro a z p hp
    unfold m
    rw [map_sub,pathEval_d,AddEquiv.apply_symm_apply,hφ _ (hp.trans sub),sub_eq_zero]
    exact patch_agree q P.opened P.surj o isOpen_univ pφ pot p hp (subset_univ _)
  have hm : (cochain ℚ X).Cycle m := Cx.cycle_d ..
  obtain ⟨u,hu,-⟩ := (Test.subdivides_all (Z := X)).acyclic
    (show (0:ℤ)+1 = 1 from rfl) (c-m) hr (hc.sub hm)
  rw [Cx.cl_eq_zero hc]
  exact (Cx.bdry_iff (show (0:ℤ)+1 = 1 from rfl) _).mpr
    ⟨u + evalZero.symm g,by rw [map_add,hu];exact sub_add_cancel ..⟩

end OrbitPair
end JSP1045.Prym.Vanishing
#print axioms JSP1045.Prym.Vanishing.OrbitPair.invariant
#print axioms JSP1045.Prym.Vanishing.OrbitPair.injective
