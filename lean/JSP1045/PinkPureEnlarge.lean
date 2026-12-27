import JSP1045.PinkPureScalar
import JSP1045.PinkPurePeriods

/-! Rational simultaneous expansion on the short space. The approximation
argument adapts OpenAI/math Pink/PureAction.lean to scalar subgroups. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink
open OAI.NumberTheory.Transcendence Groups Set Matrix Filter Topology
open JSP1045.PinkGrowth
open scoped RealApproximation Matrix.Norms.Operator ComplexConjugate
attribute [local instance 100] LieRing.ofAssociativeRing

variable {G : QGrp} {m : PointedDomain}
lemma rational_warm (G : QGrp) {x} (h : x ∈ warm (G.pts ℝ)) :
    x ∈ closure {y | y ∈ G.pts ℚ ∧ y ∈ warm (G.pts ℝ)} := by
  let u : G.pts ℝ := ⟨x,warm_le _ h⟩
  obtain ⟨V,o,e⟩ := G.steam_clear.open_comp
  have xv : x ∈ V := show u ∈ Subtype.val ⁻¹' V by rw [e]; exact (mem_warm _ u).mp h
  rw [mem_closure_iff_frequently]
  refine ((mem_closure_iff_frequently.mp (G.mist_warm h)).and_eventually
    (o.eventually_mem xv)).mono (fun y ⟨r,v⟩ => ⟨r,(mem_warm _ ⟨y,G.rat_real r⟩).mpr ?_⟩)
  rw [← e]; exact v

lemma warm_expansion (S : G.QSub) (H : RealLie G)
    (e : ∀ t : ℝ, G.ex (t • H.val) ∈ S.inside) (t : ℝ) :
    ∃ x ∈ warm (S.group.pts ℝ), S.inc x = G.ex (t • H.val) := by
  let a (u : ℝ) : S.group := ⟨(G.ex (u • H.val)).val,e u⟩
  let f (u : ℝ) : S.group.pts ℝ := ⟨a u,G.steam_clear.ex (G.clear.smul_mem u H.property)⟩
  have c : Continuous (fun u : ℝ => G.ex (u • H.val)) :=
    G.continuous_ex.comp (continuous_id.smul continuous_const)
  have ca : Continuous a := (S.inc.closedEmbedding S.injective).isEmbedding.continuous_iff.mpr c
  have d : Continuous f := ca.subtype_mk _
  have z : f 0 = 1 := by
    apply Subtype.ext
    apply S.injective
    change G.ex ((0:ℝ) • H.val) = _
    rw [zero_smul,G.ex_zero]; rfl
  refine ⟨a t,(mem_warm _ (f t)).mpr ?_,rfl⟩
  rw [← z]
  exact d.image_connectedComponent_subset 0 ⟨t,by simp,rfl⟩

lemma scalar_real {x : RealLie G} (ne : x ≠ 0) {g : G} (hg : g ∈ G.pts ℝ)
    {r : ℂ} (e : G.ad g x.val = r • x.val) : (r.re:ℂ) = r := by
  have t := congrArg G.lieCc e
  rw [G.lieCc_ad,G.real_iff.mp hg,show G.lieCc x.val = x.val from x.property,
    map_smulₛₗ,show G.lieCc x.val = x.val from x.property,e] at t
  have v : r = conj r := smul_left_injective ℂ (show x.val ≠ 0 from fun h =>
    ne (Subtype.ext h)) t
  apply Complex.ext
  · simp
  have a := congrArg Complex.im v
  rw [Complex.conj_im] at a
  simp only [Complex.ofReal_im]
  linarith

lemma expand_generators (p : m.Prime) {V : Set (RealLie m.P)} {x : RealLie m.P}
    (hx : x ∈ V) (ne : x ≠ 0) (rat : ∀ v ∈ V, ∀ σ, m.P.lieGal σ v.val = v.val)
    (H : RealLie m.P) (h : ∀ v ∈ V, ⁅H,v⁆ = v) (A : ℝ) :
    ∃ (δ : m.moves) (R : ℝ), δ.val ∈ m.P.pts ℚ ∧ A < R ∧
      ∀ v ∈ V, m.P.ad δ.val v.val = R • v.val := by
  have nz : ∃ i j, x.val.val i j ≠ 0 := by
    by_contra! t
    exact ne (Subtype.ext (Subtype.ext (Matrix.ext t)))
  obtain ⟨i,j,n⟩ := nz
  let S := scalarSub V hx n rat
  obtain ⟨B⟩ := pure_metric (p.seed m.pt)
  have b (t : ℝ) (v) (hv : v ∈ V) :
      m.P.ad (m.P.ex (t • H.val)) v.val = (Real.exp t : ℂ) • v.val := by
    have k := (adjointFlow B.J).scale (h := H) (w := v) (a := 1) (by rw [h v hv,one_smul]) t
    rw [one_mul] at k
    rw [Complex.coe_smul]
    exact congrArg Subtype.val k
  have e (t : ℝ) : m.P.ex (t • H.val) ∈ S.inside :=
    ⟨_,rfl,_,Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne',b t⟩
  obtain ⟨w,hw,k⟩ := warm_expansion S H e A
  let f (g : S.group) := (factorEntry x i j (S.inc g).val).re
  have r : Regular (factorEntry x i j) := ((action_reg x).matrix_apply i j).mul regular_const
  have c : Continuous f := Complex.continuous_re.comp
    (r.continuous_euclidean.comp (continuous_subtype_val.comp S.inc.continuous))
  have lt : A < f w := by
    simp only [f,k,factor_value n (b A x hx),Complex.ofReal_re]
    linarith [Real.add_one_le_exp A]
  obtain ⟨g,⟨q,u⟩,l⟩ := ((mem_closure_iff_frequently.mp (rational_warm _ hw)).and_eventually
    (c.continuousAt.eventually (lt_mem_nhds lt))).exists
  have y := p.peak_warm_le (warm_map S.inc.hom S.inc.continuous (fun _ => S.inc.mem_pts) u)
  refine ⟨⟨_,y⟩,f g,S.inc.mem_pts q,l,?_⟩
  have z : (S.inc g).val ∈ scalarGroup V := g.property
  obtain ⟨a,ea,d,_,hd⟩ := z
  have ag : a = S.inc g := Subtype.ext ea
  subst a
  intro v hv
  change m.P.ad (S.inc g) v.val = _ • _
  rw [hd _ hv,← Complex.coe_smul]
  simp only [f,factor_value n (hd x hx),scalar_real ne (p.moves_real y) (hd x hx)]

theorem enlarge_axis (p : m.Prime) {ι : Type} [Fintype ι] (b : LieFrame m.P ι)
    (W : Submodule ℝ (RealLie m.P))
    (rat : W ≤ Submodule.span ℝ ((W : Set _) ∩ (b.grid : Set _)))
    (H : RealLie m.P) (h : ∀ v ∈ W, ⁅H,v⁆ = v) (A : ℝ) :
    ∃ (δ : m.moves) (R : ℝ), δ.val ∈ m.P.pts ℚ ∧ A < R ∧
      ∀ v ∈ W, m.P.ad δ.val v.val = R • v.val := by
  let V := (W : Set (RealLie m.P)) ∩ (b.grid : Set (RealLie m.P))
  by_cases e : ∃ v ∈ V, v ≠ 0
  · obtain ⟨x,hx,n⟩ := e
    obtain ⟨δ,R,q,t,a⟩ := expand_generators p hx n (fun _ hv => grid_rat b hv.2)
      H (fun _ hv => h _ hv.1) A
    refine ⟨δ,R,q,t,fun v hv => ?_⟩
    have f : ∀ z ∈ Submodule.span ℝ V, m.P.ad δ.val z.val = R • z.val := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem u hu => exact a _ hu
      | zero => exact (map_zero _).trans (smul_zero R).symm
      | add u w _ _ k l =>
        change m.P.ad δ.val (u.val+w.val) = R • (u.val+w.val)
        rw [map_add,k,l,smul_add]
      | smul r u _ k =>
        change (m.P.ad δ.val).restrictScalars ℝ (r • u.val) = R • (r • u.val)
        rw [map_smul,LinearMap.restrictScalars_apply,k,smul_comm]
    exact f _ (rat hv)
  push Not at e
  have z : Submodule.span ℝ V ≤ ⊥ := Submodule.span_le.mpr fun _ hv => by simpa using e _ hv
  refine ⟨1,A+1,one_mem _,by linarith,fun v hv => ?_⟩
  rw [show v = 0 by simpa using z (rat hv)]
  change m.P.ad 1 0 = _ • (0 : m.P.lie)
  rw [map_zero,smul_zero]

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.enlarge_axis
