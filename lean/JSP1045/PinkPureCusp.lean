import JSP1045.PinkGrowthPure
import JSP1045.PinkPureRetain
import JSP1045.PinkGrowthThickCover
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Cusp positions on a pure prime domain, with compact feet and rational
nested short spaces. The reduction uses a subgroup acting integrally on
the chosen adjoint lattice. -/
noncomputable section
namespace JSP1045.PinkGrowth
open OAI.AlgebraicGeometry.ZilberPink Pink PointedDomain
open OAI.NumberTheory.Transcendence Groups Matrix Set Module
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Matrix.Norms.Operator InnerProductSpace

variable {G : QGrp} {ι : Type} [Fintype ι] {h : Hodge G} (A : AtHodge h)
  (b : LieFrame G ι)

lemma Travel.left (a : G.pts ℝ) {y g : G.pts ℝ} {z : RealLie G} (t : Travel h y g z) :
    Travel h (a*y) (a*g) (adR a.val a.property z) := by
  obtain ⟨m,k,hk,e⟩ := t
  refine ⟨?_,k,hk,?_⟩
  · simp only [Subgroup.coe_mul,_root_.mul_inv_rev,mul_assoc,inv_mul_cancel_left]
    exact m
  · change a.val * y.val = G.ex (Complex.I • G.ad a.val z.val) * (a.val*g.val) * k
    rw [← map_smul,G.ex_ad,e]
    simp only [mul_assoc,inv_mul_cancel_left]

lemma place_left (a g : G.pts ℝ) :
    adR a.val a.property (place A g) = place A (a*g) := by
  apply Subtype.ext
  change G.ad a.val (G.ad (g.val⁻¹)⁻¹ A.x.val) = G.ad ((a.val*g.val)⁻¹)⁻¹ A.x.val
  rw [inv_inv,inv_inv,map_mul,Module.End.mul_apply]

lemma weight_left (a g : G.pts ℝ) (w : RealLie G) :
    weight A g w = weight A (a*g) (adR a.val a.property w) := by
  apply congrArg (fun z => ‖A.J z‖)
  apply Subtype.ext
  change G.ad g.val⁻¹ w.val = G.ad (a.val*g.val)⁻¹ (G.ad a.val w.val)
  rw [← Module.End.mul_apply,← map_mul,_root_.mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]

lemma LieFrame.ad_grid [DecidableEq ι] (a : G.pts ℝ) (hi : b.rep a.val ∈ (QGrp.gl ι).pts ℤ)
    (v : RealLie G) (hv : v ∈ b.grid) : adR a.val a.property v ∈ b.grid := by
  change (b.rep a.val).val ∈ range (GeneralLinearGroup.map (algebraMap ℤ ℂ)) at hi
  obtain ⟨B,hB⟩ := hi
  choose z hz using (b.e.mem_span_iff_repr_mem ℤ _).mp hv
  have eq : Complex.ofReal ∘ b.e.equivFun v = fun i => (z i : ℂ) := by
    funext i
    have t : (z i : ℝ) = b.e.equivFun v i := hz i
    change ((b.e.equivFun v i : ℝ):ℂ) = _
    rw [← t,Complex.ofReal_intCast]
  apply (b.e.mem_span_iff_repr_mem ℤ _).mpr
  intro i
  refine ⟨(B.val *ᵥ z) i,?_⟩
  apply Complex.ofReal_injective
  have e := congrFun (b.rep_real a.val a.property v) i
  rw [eq] at e
  change (((B.val *ᵥ z) i : ℝ) : ℂ) = _
  rw [Complex.ofReal_intCast]
  refine Eq.trans ?_ e
  change _ = ((b.rep a.val).val.val *ᵥ fun i => (z i : ℂ)) i
  rw [← hB]
  simp [Matrix.mulVec,dotProduct]

variable {m : PointedDomain}

def PrimeReal (p : m.Prime) (g : m.moves) : m.P.pts ℝ := ⟨g.val,p.moves_real g.property⟩

lemma primeReal_continuous (p : m.Prime) : Continuous (PrimeReal p) :=
  continuous_subtype_val.subtype_mk _

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.LieFrame.ad_grid

end

/-! The unique dilating vector varies continuously along the orbit.
Its variation is given by a mixed triple bracket. -/
noncomputable section
namespace JSP1045.PinkGrowth
open OAI.AlgebraicGeometry.ZilberPink Pink
open OAI.NumberTheory.Transcendence Groups Matrix Set Module Filter Topology
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Matrix.Norms.Operator

section Axis
variable {E : Type} [LieRing E] [LieAlgebra ℝ E] [FiniteDimensional ℝ E] {x y e f : E} {W : Submodule ℝ E}

lemma Axis.variation (a : Axis x e W) (b : Axis y f W) :
    f - e = ⁅⁅f,x-y⁆,e⁆ := by
  rw [lie_sub,sub_lie,b.dil e a.mem,a.inner.comm b.mem a.mem,a.dil f b.mem]

lemma Axis.unique (a : Axis x e W) (b : Axis x f W) : f = e := by
  apply sub_eq_zero.mp
  rw [Axis.variation a b,sub_self,lie_zero,zero_lie]

end Axis

variable {G : QGrp} {h : Hodge G} (A : AtHodge h)
    {W : Submodule ℝ (RealLie G)} (w : InnerAbelian W)

lemma move_continuous :
    Continuous (fun g : G.pts ℝ =>
      ((normMap A g).toLinearMap.comp A.J.symm.toLinearMap).toContinuousLinearMap) := by
  apply continuous_iff_continuousAt.mpr
  intro g
  exact continuousAt_clm_apply.mpr fun v => (move_norm_cont A (A.J.symm v)).continuousAt

lemma fix_continuous {f : G.pts ℝ → RealLie G}
    (c : Continuous (fun g => normMap A g (f g))) :
    Continuous (fun g => A.J (f g)) := by
  refine (((move_continuous A).comp continuous_inv).clm_apply c).congr ?_
  intro g
  change normMap A g⁻¹ (A.J.symm (A.J _)) = A.J _
  rw [A.J.symm_apply_apply]
  exact congrArg A.J ((move g).symm_apply_apply _)

lemma axis_supply (g : G.pts ℝ) (w : InnerAbelian W) :
    ∃ e, Axis (place A g) e W ∧ weight A g e ≤ 2*‖A.J A.x‖ := by
  let u := move g
  obtain ⟨v,hv,b,eq⟩ := (w.map u).direction A.metric
  rw [A.square,A.square] at b
  have h : Axis A.x v (W.map u.toLinearEquiv.toLinearMap) := ⟨w.map u,hv,eq⟩
  obtain ⟨e,he,d⟩ := hv
  change u e = v at d
  subst v
  refine ⟨e,⟨w,he,fun a ha => ?_⟩,?_⟩
  · apply u.injective
    change u ⁅⁅e,place A g⁆,a⁆ = u a
    rw [LieEquiv.map_lie,LieEquiv.map_lie,
      show u (place A g) = A.x from u.apply_symm_apply _]
    exact eq _ ⟨a,ha,rfl⟩
  · change ‖A.J (u e)‖ ≤ _
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith

def direction (g : G.pts ℝ) (w : InnerAbelian W) :=
  (axis_supply A g w).choose

theorem direction_axis (g : G.pts ℝ) (w : InnerAbelian W) :
    Axis (place A g) (direction A g w) W := (axis_supply A g w).choose_spec.1

theorem direction_norm (g : G.pts ℝ) (w : InnerAbelian W) :
    ‖A.J (move g (direction A g w))‖ ≤ 2 * ‖A.J A.x‖ := (axis_supply A g w).choose_spec.2

theorem direction_continuous :
    Continuous (fun g : G.pts ℝ => normMap A g (direction A g w)) := by
  obtain ⟨B,hb,bd,-⟩ := A.bound
  apply continuous_iff_continuousAt.mpr
  intro g
  let e := direction A g w
  let c (y : G.pts ℝ) := B * (B * (2 * ‖A.J A.x‖) *
    ‖normMap A y (place A g) - A.J A.x‖) * ‖normMap A y e‖
  have cont : Continuous c := continuous_const.mul
    (continuous_const.mul (((move_norm_cont A _).sub continuous_const).norm)) |>.mul
      (move_norm_cont A e).norm
  have z : c g = 0 := by
    unfold c
    rw [show normMap A g (place A g) = A.J A.x from
      congrArg A.J ((move g).apply_symm_apply _),sub_self,norm_zero]
    ring
  have b (y : G.pts ℝ) : ‖normMap A y (direction A y w) - normMap A y e‖ ≤ c y := by
    rw [← map_sub, Axis.variation (direction_axis A g w) (direction_axis A y w)]
    change ‖A.J (move y _)‖ ≤ _
    rw [LieEquiv.map_lie,LieEquiv.map_lie,map_sub,
      show move y (place A y) = A.x from (move y).apply_symm_apply _]
    refine (bd _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((bd _ _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (direction_norm A y w) hb) (norm_nonneg _))) hb)
      (norm_nonneg _) |>.trans ?_)
    rw [map_sub]
    exact le_rfl
  have t : Tendsto (fun y => normMap A y (direction A y w) - normMap A y e)
      (𝓝 g) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (z ▸ cont.tendsto g) (fun _ => norm_nonneg _) b
  have h := t.add ((move_norm_cont A e).tendsto g)
  simp only [sub_add_cancel,zero_add] at h
  exact h

theorem direction_fixed :
    Continuous (fun g : G.pts ℝ => A.J (direction A g w)) :=
  fix_continuous A (f := fun g => direction A g w) (direction_continuous A w)

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.direction_continuous
#print axioms JSP1045.PinkGrowth.direction_fixed

end

/-! Approximate a ray by finitely many integral rays, in such a way
that their convex hull contains a whole relative neighbourhood. -/
noncomputable section
namespace JSP1045.PinkGrowth
open Set Filter Topology Module

lemma rational_box {ι : Type} [Fintype ι] (x : ι → ℝ)
    {U : Set (ι → ℝ)} (h : U ∈ 𝓝 x) :
    ∃ T : Finset (ι → ℝ), (∀ y ∈ T, y ∈ U ∧ ∀ i, ∃ q : ℚ, y i = q) ∧
      ∀ᶠ z in 𝓝 x, ∃ w : T → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • i.val = z := by
  classical
  obtain ⟨r,p,d⟩ := Metric.mem_nhds_iff.mp h
  choose a l m using fun i => exists_rat_btwn (show x i-r < x i by linarith)
  choose b n u using fun i => exists_rat_btwn (show x i < x i+r by linarith)
  let t (i : ι) : Set ℝ := {(a i : ℝ),(b i : ℝ)}
  have k : (Set.pi univ t).Finite :=
    Set.Finite.pi (fun _ => (finite_singleton _).insert _)
  refine ⟨k.toFinset,fun y hy => ?_,?_⟩
  · have z (i) : y i = (a i : ℝ) ∨ y i = (b i : ℝ) :=
      k.mem_toFinset.mp hy i (mem_univ _)
    constructor
    · apply d
      rw [Metric.mem_ball,dist_pi_lt_iff p]
      intro i
      rw [Real.dist_eq,abs_lt]
      rcases z i with e|e <;> rw [e] <;> constructor <;> linarith [l i,m i,n i,u i]
    · intro i
      rcases z i with e|e
      · exact ⟨a i,e⟩
      · exact ⟨b i,e⟩
  have near : ∀ᶠ z in 𝓝 x, ∀ i, z i ∈ Ioo (a i : ℝ) (b i) :=
    eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually
      (Ioo_mem_nhds (m i) (n i))
  filter_upwards [near] with y hy
  have e : y ∈ convexHull ℝ (k.toFinset : Set (ι → ℝ)) := by
    rw [k.coe_toFinset]
    apply mem_convexHull_pi
    intro i _
    rw [show t i = {(a i : ℝ),(b i : ℝ)} from rfl,convexHull_pair,
      segment_eq_Icc ((m i).trans (n i)).le]
    exact Ioo_subset_Icc_self (hy i)
  obtain ⟨c,hc,d,f⟩ := Finset.mem_convexHull'.mp e
  exact ⟨fun i => c i.val,fun i => hc _ i.property,by simpa only [Finset.sum_coe_sort_eq_attach,← Finset.sum_attach k.toFinset c] using d,by simpa only [Finset.sum_coe_sort_eq_attach,← Finset.sum_attach k.toFinset (fun y => c y • y)] using f⟩

variable {E : Type} [AddCommGroup E] [Module ℝ E] {L : Submodule ℤ E}
  {ι : Type} [Fintype ι] {v : ι → E}

lemma clear_finite (hv : ∀ i, v i ∈ L) (x : ι → ℝ) (h : ∀ i, ∃ q : ℚ, x i = q) :
    ∃ t : ℕ, 0 < t ∧ (t:ℝ) • Fintype.linearCombination ℝ v x ∈ L := by
  choose q d using h
  rw [Fintype.linearCombination_apply]
  suffices ∀ T : Finset ι, ∃ t : ℕ, 0 < t ∧ (t:ℝ) • ∑ i ∈ T, x i • v i ∈ L from
    this Finset.univ
  classical
  intro T
  induction T using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert i T hi ih =>
    obtain ⟨t,p,y⟩ := ih
    refine ⟨(q i).den * t,Nat.mul_pos (q i).den_pos p,?_⟩
    have e : ((q i).den:ℝ) * x i = (q i).num := by
      rw [d i,Rat.cast_def]
      have : (0:ℝ) < (q i).den := by exact_mod_cast (q i).den_pos
      field_simp
    rw [Finset.sum_insert hi,Nat.cast_mul,smul_add,mul_smul]
    apply L.add_mem
    · rw [smul_comm,smul_smul ((q i).den : ℝ),e,Int.cast_smul_eq_zsmul,Nat.cast_smul_eq_nsmul]
      exact L.toAddSubmonoid.nsmul_mem (L.smul_mem _ (hv i)) _
    rw [mul_smul,Nat.cast_smul_eq_nsmul]
    exact L.toAddSubmonoid.nsmul_mem y _

theorem finite_directions [FiniteDimensional ℝ E] {W : Submodule ℝ E}
    (rat : W ≤ Submodule.span ℝ ((W : Set E) ∩ (L : Set E)))
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (J : E ≃ₗ[ℝ] F) {X : Type} {u : Filter X} {d : X → E} {e : E}
    (ne : e ≠ 0) (he : e ∈ W) (hd : ∀ x, d x ∈ W)
    (c : Tendsto (fun x => J (d x)) u (𝓝 (J e))) {ε : ℝ} (p : 0 < ε) :
    ∃ (I : Type) (_ : Fintype I) (v : I → E),
      (∀ i, v i ∈ W ∧ v i ≠ 0 ∧ ‖J (v i) - J e‖ < ε ∧ ∃ t : ℕ, 0 < t ∧ (t:ℝ) • v i ∈ L) ∧
      ∀ᶠ x in u, ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • v i = d x := by
  obtain ⟨f,hf,w,a⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ ((W : Set E) ∩ (L : Set E))
  let l := Fintype.linearCombination ℝ f
  have inj : Function.Injective l := linearIndependent_iff_injective_fintypeLinearCombination.mp a
  obtain ⟨k,hk⟩ := l.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have ran : LinearMap.range l = W := by
    unfold l
    rw [Fintype.range_linearCombination,w]
    exact le_antisymm (Submodule.span_le.mpr inter_subset_left) rat
  have r (z : E) (hz : z ∈ W) : l (k z) = z := by
    obtain ⟨v,rfl⟩ : z ∈ LinearMap.range l := by rw [ran]; exact hz
    exact congrArg l (DFunLike.congr_fun hk v)
  let j := J.toLinearMap.comp l
  have co := j.toContinuousLinearMap.continuous.continuousAt (x := k e)
  have eq : j (k e) = J e := congrArg J (r e he)
  have h : ∀ᶠ y in 𝓝 (k e), j y ≠ 0 ∧ ‖j y - J e‖ < ε := by
    have t : Tendsto j (𝓝 (k e)) (𝓝 (J e)) := by rw [← eq]; exact co.tendsto
    exact (t.eventually (eventually_ne_nhds (by simpa using ne))).and
      ((t.eventually (Metric.ball_mem_nhds _ p)).mono fun y hy => by rwa [← dist_eq_norm])
  obtain ⟨T,uT,b⟩ := rational_box _ h
  refine ⟨T,inferInstance,fun i => l i.val,fun i => ?_,?_⟩
  · obtain ⟨⟨m,n⟩,q⟩ := uT i.val i.property
    exact ⟨ran.le ⟨i.val,rfl⟩,fun z => m ((congrArg J (show l i.val = 0 from z)).trans (map_zero J)),
      n,clear_finite (v := f) (L := L) (fun i => (hf i).2) _ q⟩
  · have t : Tendsto (fun x => k (d x)) u (𝓝 (k e)) := by
      have a := (k.comp J.symm.toLinearMap).toContinuousLinearMap.continuous.continuousAt.tendsto.comp c
      simpa [Function.comp_def] using a
    filter_upwards [t.eventually b] with x hx
    obtain ⟨w,p,t,h⟩ := hx
    exact ⟨w,p,t,by rw [← r (d x) (hd x),← h,map_sum]; simp only [map_smul]⟩

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.finite_directions
