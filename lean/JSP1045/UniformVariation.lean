module
public import JSP1045.UniformCrossings
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Coarea for paths in one coordinate via indicator functions. Uniform
semialgebraic paths have length bounded by a fixed multiple of the radius
of their image. No isotopy and no smoothness in the parameters is needed. -/
@[expose] public noncomputable section
namespace JSP1045.PanelGrowth

open Set Topology MeasureTheory
open scoped unitInterval
open OAI.NumberTheory.Transcendence Geo

variable {T : Type} [SACoord T]

theorem uniform_variation {f : T × I → ℝ} (sf : SA univ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, Continuous (fun t => f (u,t)) →
      ∀ R, (∀ t, |f (u,t)| ≤ R) → ∀ (n : ℕ) (t : ℕ → I), Monotone t →
        ∑ i ∈ Finset.range n, |f (u,t (i+1)) - f (u,t i)| ≤ C * R := by
  obtain ⟨N,h⟩ := uniform_crossings sf
  refine ⟨2*N,by positivity,fun u cu R hr n t ht => ?_⟩
  have hR := (abs_nonneg _).trans (hr 0)
  let y := fun i => f (u,t i)
  let A (i) := Ioo (min (y i) (y (i+1))) (max (y i) (y (i+1)))
  let g i := (A i).indicator (fun _ => (1:ℝ))
  have hg (i) : Integrable (g i) := by
    exact (integrableOn_const (s := A i) (by unfold A; rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).integrable_indicator
      measurableSet_Ioo
  have hi (i) : (∫ r, g i r) = |y (i+1) - y i| := by
    rw [show (fun r => g i r) = g i from rfl]
    unfold g A
    rw [integral_indicator measurableSet_Ioo,setIntegral_const,
      Real.volume_real_Ioo_of_le (min_le_max),smul_eq_mul,mul_one]
    rcases le_total (y i) (y (i+1)) with e|e
    · rw [min_eq_left e,max_eq_right e,abs_of_nonneg (sub_nonneg.mpr e)]
    · rw [min_eq_right e,max_eq_left e,abs_of_nonpos (sub_nonpos.mpr e),neg_sub]
  have a (r) : ∑ i ∈ Finset.range n, g i r ≤ (N:ℝ) := by
    have k := h u cu r n t ht
    have eq : ∑ i ∈ Finset.range n, g i r =
        (((Finset.range n).filter fun i => r ∈ A i).card : ℝ) := by
      simp [g,Set.indicator,Finset.sum_boole]
      apply congrArg Finset.card; ext i; simp only [Finset.mem_filter]
    rw [eq]
    exact_mod_cast k
  let G := (Ioo (-R) R).indicator (fun _ => (N:ℝ))
  have hG : Integrable G :=
    (integrableOn_const (s := Ioo (-R) R) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Ioo
  calc
    _ = ∑ i ∈ Finset.range n, ∫ r, g i r := Finset.sum_congr rfl (fun i _ => (hi i).symm)
    _ = ∫ r, ∑ i ∈ Finset.range n, g i r := (integral_finsetSum _ (fun i _ => hg i)).symm
    _ ≤ ∫ r, G r := by
      apply integral_mono (integrable_finsetSum _ (fun i _ => hg i)) hG
      intro r
      by_cases z : r ∈ Ioo (-R) R
      · exact (a r).trans_eq (Set.indicator_of_mem z (fun _ => (N:ℝ))).symm
      have e (i) : r ∉ A i := by
        intro h
        exact z ⟨lt_of_le_of_lt (le_min (abs_le.mp (hr _)).1 (abs_le.mp (hr _)).1) h.1,
          h.2.trans_le (max_le (abs_le.mp (hr _)).2 (abs_le.mp (hr _)).2)⟩
      simp [G,g,indicator_of_notMem,z,e]
    _ = _ := by
      unfold G
      rw [integral_indicator measurableSet_Ioo,setIntegral_const,
        Real.volume_real_Ioo_of_le (neg_le_self hR),smul_eq_mul]
      ring

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.uniform_variation
