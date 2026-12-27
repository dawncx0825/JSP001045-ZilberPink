import OAI.NumberTheory.Transcendence.Geo.An.Noetherian
import OAI.NumberTheory.Transcendence.Exponential.Siegel.NormalSeries

/-! Local stabilization of common zero sets, including at the boundary
of a tube. Noetherianity of germs by itself only supplies a neighbourhood
depending on the tested function. We apply it to successive tails of
one holomorphic generating function and obtain a common neighbourhood. -/

noncomputable section
namespace JSP1045.PinkBridge
namespace ZeroTests
open OAI.NumberTheory.Transcendence Analytic Filter Topology Set Metric

variable {X : Type} [TopologicalSpace X] [Plots X] [CManifold X]

theorem dependence {x : X} {u : ℕ → X → ℂ} (h : ∀ n, HolAt (u n) x) :
    ∃ (n : ℕ) (c : Fin n → X → ℂ), (∀ i, HolAt (c i) x) ∧
      ∀ᶠ z in 𝓝 x, u n z = ∑ i, c i z * u i.val z := by
  let a (i : ℕ) := holGerm x (u i)
  let f : ℕ →o Submodule (HolOs x) (HolOs x) :=
    ⟨fun n => Submodule.span (HolOs x) (range fun i : Fin n => a i.val), by
      intro n m hn
      refine Submodule.span_mono ?_
      rintro _ ⟨i,rfl⟩
      exact ⟨⟨i.val,i.isLt.trans_le hn⟩,rfl⟩⟩
  obtain ⟨n,e⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance f
  have m : a n ∈ Submodule.span (HolOs x) (range fun i : Fin n => a i.val) := by
    change a n ∈ f n
    rw [e (n+1) (by omega)]
    exact Submodule.subset_span ⟨⟨n,by omega⟩,rfl⟩
  obtain ⟨b,eq⟩ := (Submodule.mem_span_range_iff_exists_fun (HolOs x)).mp m
  refine ⟨n,fun i => (b i).rep,fun i => (b i).holAt_rep,?_⟩
  have hp (i : Fin n) := (b i).holAt_rep.mul (h i.val)
  apply (holGerm_eq_iff (h n) (RegAt.sum fun i _ => hp i)).mp
  rw [holGerm_sum hp]
  exact eq.symm.trans (Finset.sum_congr rfl fun i _ => by
    rw [holGerm_mul (b i).holAt_rep (h i.val),HolOs.holGerm_rep]; rfl)

omit [Plots X] [CManifold X] in
lemma expansion {n : ℕ} {u : ℕ → X × ℂ → ℂ} {y : X} {t : ℂ}
    (h : ∀ i < n, u i (y,t) = t * u (i+1) (y,t)) (i : ℕ) (hi : i ≤ n) :
    u i (y,t) = t^(n-i) * u n (y,t) := by
  induction hi using Nat.decreasingInduction with
  | self => simp
  | of_succ i hi ih =>
    rw [h i hi,ih,show n - i = n - (i+1) + 1 by omega,pow_succ',mul_assoc]

theorem uniform_tail {x : X} {u : ℕ → X × ℂ → ℂ}
    (h : ∀ n, HolAt (u n) (x,0)) :
    ∃ n : ℕ, ∀ᶠ z in 𝓝 (x,(0:ℂ)), (∀ i < n, u i z = z.2 * u (i+1) z) → u 0 z = 0 := by
  obtain ⟨n,c,hc,eq⟩ := dependence h
  let f (z : X × ℂ) := ∑ i, c i z * z.2 ^ (n-i.val)
  have cts : ContinuousAt f (x,0) := (RegAt.sum (s := Finset.univ) fun i _ =>
    (hc i).mul (regAt_snd.pow (n-i.val))).continuousAt
  have zero : f (x,0) = 0 := Finset.sum_eq_zero fun i _ => by
    rw [zero_pow (Nat.sub_ne_zero_of_lt i.isLt),mul_zero]
  refine ⟨n,?_⟩
  filter_upwards [cts.eventually_ne (show f (x,0) ≠ 1 by rw [zero]; exact zero_ne_one),eq]
    with z nz e a
  have w (i : ℕ) (hi : i ≤ n) : u i z = z.2 ^ (n-i) * u n z := expansion a i hi
  have t : u n z = f z * u n z := by
    unfold f
    rw [Finset.sum_mul]
    refine e.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [w i i.isLt.le,mul_assoc]
  have q : u n z = 0 := by
    by_contra ne
    exact nz (mul_right_cancel₀ ne (t.symm.trans (one_mul _).symm))
  rw [w 0 (Nat.zero_le _),q,mul_zero]

variable {ι : Type} [Fintype ι] {x : ι → ℂ} {a : ℕ → (ι → ℂ) → ℂ}

def tail (a : ℕ → (ι → ℂ) → ℂ) (i : ℕ) (z : (ι → ℂ) × ℂ) :=
  ∑' k : ℕ, a (i+k) z.1 * z.2^k

lemma series (i : ℕ) {t : ℂ} (ht : ‖t‖ < 1/2)
    (b : ∀ᶠ y in 𝓝 x, ∀ n, AnalyticAt ℂ (a n) y ∧ ‖a n y‖ ≤ 1) :
    NormalSeriesAt (fun (k : ℕ) (z : (ι → ℂ) × ℂ) => a (i+k) z.1 * z.2^k) (x,t) := by
  refine ⟨fun k => (1/2 : ℝ)^k,
    summable_geometric_of_lt_one (by norm_num) (by norm_num),?_⟩
  filter_upwards [(continuous_fst.tendsto (x,t)).eventually b,
    (continuous_snd.norm.tendsto (x,t)).eventually (gt_mem_nhds ht)] with z hz l k
  refine ⟨(((hz _).1.differentiableAt.comp z differentiableAt_fst).mul
    (differentiableAt_snd.pow _)),?_⟩
  rw [norm_mul,norm_pow]
  exact (mul_le_of_le_one_left (by positivity) (hz _).2).trans
    (pow_le_pow_left₀ (norm_nonneg _) (le_of_lt l) _)

lemma recurrence (i : ℕ) {t : ℂ} (ht : ‖t‖ < 1/2)
    (b : ∀ᶠ y in 𝓝 x, ∀ n, AnalyticAt ℂ (a n) y ∧ ‖a n y‖ ≤ 1) :
    tail a i (x,t) = a i x + t * tail a (i+1) (x,t) := by
  unfold tail
  rw [(series i ht b).summable.tsum_eq_zero_add,← tsum_mul_left]
  simp only [Nat.add_zero,pow_zero,mul_one]
  refine congrArg (_ + ·) (tsum_congr fun k => ?_)
  rw [show i + (k+1) = i+1+k by omega,pow_succ,mul_comm t,mul_assoc]

lemma uniform_zero (b : ∀ᶠ y in 𝓝 x, ∀ n, AnalyticAt ℂ (a n) y ∧ ‖a n y‖ ≤ 1) :
    ∃ n : ℕ, ∀ᶠ y in 𝓝 x, (∀ i < n, a i y = 0) → ∀ i, a i y = 0 := by
  have h : ‖(0:ℂ)‖ < 1/2 := by norm_num
  obtain ⟨n,e⟩ := uniform_tail (x := x) (u := tail a)
    (fun i => holAt_of_analyticAt (series i h b).analyticAt)
  rw [nhds_prod_eq,eventually_prod_iff] at e
  obtain ⟨U,u,V,v,f⟩ := e
  refine ⟨n,?_⟩
  filter_upwards [u,b.eventually_nhds] with y hy by' low
  have base : ∀ᶠ t : ℂ in 𝓝 0, tail a 0 (y,t) = 0 := by
    filter_upwards [v,continuous_norm.continuousAt.eventually (gt_mem_nhds h)] with t hv ht
    apply f hy hv
    intro i hi
    rw [recurrence i ht by',low _ hi,zero_add]
  have step (i : ℕ) (z : ∀ᶠ t in 𝓝[≠] (0:ℂ), tail a i (y,t) = 0) : a i y = 0 := by
    have ct : ContinuousAt (fun t => tail a i (y,t)) 0 :=
      (series i h by').analyticAt.continuousAt.comp (f := fun t => (y,t))
        (continuousAt_const.prodMk_nhds continuousAt_id)
    have h0 : tail a i (y,0) = 0 := by
      by_contra hn
      obtain ⟨_,e,e'⟩ := (z.and ((ct.eventually_ne hn).filter_mono nhdsWithin_le_nhds)).exists
      exact e' e
    simpa [recurrence i h by'] using h0
  intro i
  apply step
  induction i with
  | zero => exact base.filter_mono nhdsWithin_le_nhds
  | succ i ih =>
    filter_upwards [ih,self_mem_nhdsWithin,
      (continuous_norm.continuousAt.eventually (gt_mem_nhds h)).filter_mono nhdsWithin_le_nhds]
      with t ht nt st
    rw [recurrence i st by',step i ih,zero_add] at ht
    exact (mul_eq_zero.mp ht).resolve_left nt

end ZeroTests
end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.ZeroTests.uniform_tail
#print axioms JSP1045.PinkBridge.ZeroTests.uniform_zero
