import OAI.NumberTheory.Transcendence.Geo.Analytic.SCV
import OAI.NumberTheory.Transcendence.Geo.An.IFT
import OAI.NumberTheory.Transcendence.Exponential.Siegel.NormalSeries
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! First jets of a normally convergent series with a single dominant summand. -/
noncomputable section
namespace JSP1045.PinkBridge
open Filter Topology Metric OAI.NumberTheory.Transcendence.Analytic

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {ι : Type} {i : ι} {x : E} {r : ι → E → ℂ} {v : ι → E → F}

omit [NormedSpace ℂ E] in
private lemma uniform_gap (hc : ∀ k, ContinuousAt (r k) x)
    (lt : ∀ k, k ≠ i → ‖r k x‖ < 1)
    {m : ℕ} {u : ι → ℝ} (hu : Summable u)
    (bd : ∀ᶠ y in 𝓝 x, ∀ k, ‖r k y‖ ^ m ≤ u k) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ᶠ y in 𝓝 x, ∀ k, k ≠ i → ‖r k y‖ ≤ ρ := by
  let S := {k | ¬u k < (1/2:ℝ)^m}
  have hs : S.Finite := mem_cofinite.mp (hu.tendsto_cofinite_zero.eventually
    (gt_mem_nhds (by positivity : 0 < (1/2:ℝ)^m)))
  have b : ∀ᶠ ρ : ℝ in 𝓝[<] 1, ∀ k ∈ S, k ≠ i → ‖r k x‖ < ρ := by
    apply (eventually_all_finite hs).mpr
    intro k _
    by_cases h : k = i
    · exact .of_forall fun _ ne => (ne h).elim
    · exact ((lt_mem_nhds (lt k h) : Set.Ioi _ ∈ 𝓝 (1:ℝ)) |>
        eventually_mem_set.mpr |>.filter_mono nhdsWithin_le_nhds).mono fun _ a _ => a
  obtain ⟨ρ,hρ,e,l⟩ := (b.and ((eventually_gt_nhds (by norm_num : (1/2:ℝ) < 1)
    |>.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
  have ev : ∀ᶠ y in 𝓝 x, ∀ k ∈ S, k ≠ i → ‖r k y‖ ≤ ρ := by
    apply (eventually_all_finite hs).mpr
    intro k hk
    by_cases h : k = i
    · exact .of_forall fun _ ne => (ne h).elim
    · exact ((hc k).norm.eventually (ge_mem_nhds (hρ k hk h))).mono fun _ a _ => a
  refine ⟨ρ, lt_trans (by norm_num) e,l,?_⟩
  filter_upwards [ev,bd] with y hy h k ne
  by_cases s : k ∈ S
  · exact hy k s ne
  · have p : u k < (1/2:ℝ)^m := by simpa [S] using s
    exact ((lt_of_pow_lt_pow_left₀ m (by norm_num) ((h k).trans_lt p)).trans e).le

theorem normal_jets (hr : ∀ᶠ y in 𝓝 x, ∀ k, DifferentiableAt ℂ (r k) y ∧
      DifferentiableAt ℂ (v k) y)
    (hi : ∀ᶠ y in 𝓝 x, r i y = 1) (lt : ∀ k, k ≠ i → ‖r k x‖ < 1)
    {m : ℕ} {u : ι → ℝ} (hu : Summable u)
    (bd : ∀ᶠ y in 𝓝 x, ∀ k, ‖r k y‖ ^ m ≤ u k ∧ ‖r k y ^ m • v k y‖ ≤ u k) :
    let A := fun (n : ℕ) (y : E) => ∑' k, r k y ^ n • v k y
    Tendsto (fun n => A n x) atTop (𝓝 (v i x)) ∧
    Tendsto (fun n => fderiv ℂ (A n) x) atTop (𝓝 (fderiv ℂ (v i) x)) ∧
    ∀ᶠ n in atTop, ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ (A n) y := by
  classical
  intro A
  obtain ⟨ρ,pos,ltρ,gap⟩ := uniform_gap
    (fun k => (hr.self_of_nhds k).1.continuousAt) lt hu
    (bd.mono fun _ h k => (h k).1)
  let B (n : ℕ) := ρ ^ (n-m) * ∑' k, u k
  have bzero : Tendsto B atTop (𝓝 0) := by
    simpa [B] using ((tendsto_pow_atTop_nhds_zero_of_lt_one pos.le ltρ).comp
      (tendsto_sub_atTop_nat m)).mul_const (∑' k, u k)
  have ev : ∀ᶠ y in 𝓝 x, ∀ n ≥ m,
      DifferentiableAt ℂ (A n) y ∧ ‖A n y - v i y‖ ≤ B n := by
    filter_upwards [(hr.and (hi.and (gap.and bd))).eventually_nhds] with y hy n hn
    have ns : NormalSeriesAt (fun k z => r k z ^ n • v k z) y := by
      refine ⟨u,hu,?_⟩
      filter_upwards [hy] with z hz k
      refine ⟨((hz.1 k).1.pow _).smul (hz.1 k).2,?_⟩
      have a : ‖r k z‖ ≤ 1 := by
        by_cases hk : k = i
        · rw [hk,hz.2.1,norm_one]
        exact (hz.2.2.1 k hk).trans ltρ.le
      rw [norm_smul,norm_pow]
      have b := (hz.2.2.2 k).2
      rw [norm_smul,norm_pow] at b
      exact (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (norm_nonneg _) a hn) (norm_nonneg _)).trans b
    refine ⟨ns.differentiableAt,?_⟩
    have one : HasSum (fun k : ι => if k = i then v i y else 0) (v i y) :=
      hasSum_ite_eq i _
    refine (ns.summable.hasSum.sub one).norm_le_of_bounded
      (hu.hasSum.mul_left (ρ^(n-m))) fun k => ?_
    obtain ⟨_,eq,a,b⟩ := hy.self_of_nhds
    split_ifs with hk
    · subst k
      rw [eq,one_pow,one_smul,sub_self,norm_zero]
      exact mul_nonneg (by positivity) ((norm_nonneg _).trans (b i).2)
    rw [sub_zero,show n = n-m+m from (Nat.sub_add_cancel hn).symm,pow_add,mul_smul,norm_smul,norm_pow,Nat.add_sub_cancel]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (a k hk) _) (b k).2
      (norm_nonneg _) (by positivity)
  obtain ⟨R,hR,h⟩ := Metric.eventually_nhds_iff.mp (ev.and hr)
  have hx := ev.self_of_nhds
  refine ⟨tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      ((eventually_ge_atTop m).mono fun n hn => (hx n hn).2) bzero),?_,
    (eventually_ge_atTop m).mono fun n hn => ev.mono fun _ a => (a n hn).1⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have lim : Tendsto (fun n => (B n + B n)/R) atTop (𝓝 0) := by
    simpa using (bzero.add bzero).div_const R
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ lim
  filter_upwards [eventually_ge_atTop m] with n hn
  have dv := (hr.self_of_nhds i).2
  rw [← fderiv_sub (hx n hn).1 dv]
  apply Complex.norm_fderiv_le_div_of_mapsTo_ball _ _ hR
  · intro z hz
    exact (((h hz).1 n hn).1.sub ((h hz).2 i).2).differentiableWithinAt
  · intro z hz
    exact (dist_le_norm_add_norm ..).trans (add_le_add ((h hz).1 n hn).2 (hx n hn).2)

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.normal_jets

namespace JSP1045.PinkBridge
open Filter Topology OAI.NumberTheory.Transcendence.Analytic

theorem jet_immersion {I J : Type} [Fintype I] [Fintype J]
    {a : I → ℂ} {f : (I → ℂ) → J → ℂ}
    {A : ℕ → (I → ℂ) → J → ℂ} {g : (J → ℂ) → J → ℂ}
    (hf : HolAt f a) (hg : HolAt g (f a)) (imm : HolImmersionAt (g ∘ f) a)
    (val : Tendsto (fun n => A n a) atTop (𝓝 (f a)))
    (jet : Tendsto (fun n => fderiv ℂ (A n) a) atTop (𝓝 (fderiv ℂ f a)))
    (reg : ∀ᶠ n in atTop, ∀ᶠ y in 𝓝 a, DifferentiableAt ℂ (A n) y) :
    ∀ᶠ n in atTop, HolImmersionAt (g ∘ A n) a := by
  have u := (hg.analyticAt.fderiv.continuousAt.tendsto.comp val).prodMk_nhds jet
  have c : Continuous (fun t : ((J → ℂ) →L[ℂ] (J → ℂ)) × ((I → ℂ) →L[ℂ] (J → ℂ)) =>
      t.1.comp t.2) := continuous_fst.clm_comp continuous_snd
  have inj := imm.fderiv_injective
  rw [fderiv_comp _ hg.analyticAt.differentiableAt hf.analyticAt.differentiableAt] at inj
  have lim := (c.tendsto _).comp u
  have openI := ContinuousLinearMap.isOpen_injective.mem_nhds inj
  filter_upwards [reg, val.eventually hg.eventually, lim.eventually openI] with n e v j
  have h : HolAt (A n) a := holAt_of_analyticAt (analyticAt_iff.mpr e)
  apply HolImmersionAt.of_fderiv_injective (v.comp h)
  rw [fderiv_comp _ v.analyticAt.differentiableAt e.self_of_nhds]
  exact j

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.jet_immersion
