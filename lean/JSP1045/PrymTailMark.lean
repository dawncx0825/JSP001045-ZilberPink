import JSP1045.PrymDiskLift
/-! A single rational transition on a tail of a continuous marked path,
and correction of a logarithm whose error tends to a constant. -/
noncomputable section
namespace JSP1045.Prym.Disk
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink HodgeMetric Coefficients
open Filter Topology Set
open scoped unitInterval

variable {H : Hall} {n : Type} [DecidableEq n] [Fintype n]
local notation "tail" => 𝓝[>] (0 : I)

theorem align (V : ArithmeticSystem 2 H n) {s t : I → H.Mark}
    (h : ∀ᶠ i in tail, ContinuousAt s i ∧ ContinuousAt t i ∧ H.loc (s i) = H.loc (t i)) :
    ∃ T : GL n ℚ, ∀ᶠ i in tail, ∃ e : H.loc (s i) = H.loc (t i), V.shift _ _ e = T := by
  obtain ⟨u,p,d⟩ := (nhdsGT_basis_Ioc_of_exists_gt ⟨(1:I),zero_lt_one⟩).mem_iff.mp h
  let U := Ioo (0:I) u
  have a (i : I) (hi : i ∈ U) := d (Ioo_subset_Ioc_self hi)
  have : LocallyPathConnectedSpace I := (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).locallyPathConnectedSpace
  have : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.mp
    (isOpen_Ioo.isConnected_iff_isPathConnected.mp (isConnected_Ioo p))
  let f : C(U,H.Mark) := ⟨_,(show ContinuousOn s U from
    fun i hi => (a i hi).1.continuousWithinAt).domRestrict⟩
  let g : C(U,H.Mark) := ⟨_,(show ContinuousOn t U from
    fun i hi => (a i hi).2.1.continuousWithinAt).domRestrict⟩
  have e (x : U) : H.loc (f x) = H.loc (g x) := (a x.val x.prop).2.2
  obtain ⟨v⟩ := (inferInstance : Nonempty U)
  refine ⟨V.shift _ _ (e v),?_⟩
  filter_upwards [Ioo_mem_nhdsGT p] with i hi using ⟨e ⟨i,hi⟩,V.shift_eq f g e ⟨i,hi⟩ v⟩

theorem correct {f z : I → ℂ}
    (c : ∀ᶠ i in tail, ContinuousAt f i ∧ ContinuousAt z i ∧ f i ≠ 0)
    (h : Tendsto (fun i => Puiseux.q (z i) / f i) tail (𝓝 1)) :
    ∃ (u : I → ℂ) (k : ℂ), Tendsto (fun i => u i - z i) tail (𝓝 k) ∧
      ∀ᶠ i in tail, ContinuousAt u i ∧ Puiseux.q (u i) = f i := by
  obtain ⟨l,a,e⟩ := lift_q one_ne_zero
  let g i := Puiseux.q (z i) / f i
  refine ⟨fun i => z i - l (g i),-l 1,?_,?_⟩
  · simpa only [sub_sub_cancel_left,Function.comp_apply] using (a.continuousAt.tendsto.comp h).neg
  filter_upwards [c,h.eventually a.eventually_analyticAt,h.eventually e] with i ci ai ei
  have cg : ContinuousAt g i := (Puiseux.continuous_q.continuousAt.comp ci.2.1).div ci.1 ci.2.2
  refine ⟨ci.2.1.sub (ai.continuousAt.tendsto.comp cg),?_⟩
  apply mul_right_cancel₀ (Puiseux.q_ne (l (g i)))
  rw [← Puiseux.q_add,sub_add_cancel,show Puiseux.q (l (g i)) = _ from ei,
    mul_div_cancel₀ _ ci.2.2]

end JSP1045.Prym.Disk
#print axioms JSP1045.Prym.Disk.align
#print axioms JSP1045.Prym.Disk.correct
