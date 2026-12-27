import JSP1045.PrymNeckSmooth
import JSP1045.PrymNeckPrimitive
import Mathlib.Analysis.Normed.Module.Convex

/-! Continuous dependence of horizontal arc integrals on the time and
the two endpoints. Continuity of the endpoints is only needed at zero. -/
noncomputable section
set_option maxHeartbeats 230000
namespace JSP1045.Prym.Neck
open Filter Topology Metric Set MeasureTheory
local notation "D" => ℂ × ℂ
def chord (a b t : ℂ) (x : ℝ) : D := ((1-x:ℂ) * a + x * b,t)
def lineValue (w : D → ℂ) (a b t : ℂ) :=
  ∫ x in (0:ℝ)..1, w (chord a b t x) * (b-a)

lemma chord_in {a b t : ℂ} {r : ℝ} (ha : ‖a‖ < r) (hb : ‖b‖ < r)
    (ht : ‖t‖ < r) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : chord a b t u ∈ ball 0 r := by
  have e : (1-u) • a + u • b ∈ ball (0:ℂ) r :=
    convex_ball (0:ℂ) r (mem_ball_zero_iff.mpr ha) (mem_ball_zero_iff.mpr hb)
      (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel _ _)
  rw [mem_ball_zero_iff,Prod.norm_def]
  refine max_lt ?_ ht
  simpa only [chord,Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one] using! mem_ball_zero_iff.mp e

lemma chord_cont (a b t : ℂ) : Continuous (chord a b t) := by unfold chord;fun_prop

lemma line_integrable {a b t : ℂ} {r : ℝ} {w : D → ℂ} (hw : ContinuousOn w (ball 0 r))
    (ha : ‖a‖ < r) (hb : ‖b‖ < r) (ht : ‖t‖ < r) :
    IntervalIntegrable (fun x => w (chord a b t x) * (b-a)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  exact (hw.comp (chord_cont a b t).continuousOn
    (fun _ h => chord_in ha hb ht h)).mul continuousOn_const

lemma line_cont {r : ℝ} {w : D → ℂ} (hw : ContinuousOn w (ball 0 r))
    {a b t : ℂ} (ha : ‖a‖ < r) (hb : ‖b‖ < r) (ht : ‖t‖ < r) :
    ContinuousAt (fun z : D × ℂ => lineValue w z.1.1 z.1.2 z.2) ((a,b),t) := by
  let U := {z : D × ℂ | ‖z.1.1‖ < r ∧ ‖z.1.2‖ < r ∧ ‖z.2‖ < r}
  have hu : U ∈ 𝓝 ((a,b),t) :=
    (isOpen_lt (by fun_prop : Continuous (fun z : D × ℂ => ‖z.1.1‖)) continuous_const |>.inter
      ((isOpen_lt (by fun_prop : Continuous (fun z : D × ℂ => ‖z.1.2‖)) continuous_const).inter
      (isOpen_lt (by fun_prop : Continuous (fun z : D × ℂ => ‖z.2‖)) continuous_const))).mem_nhds
        ⟨ha,hb,ht⟩
  apply ContinuousWithinAt.continuousAt _ hu
  rw [continuousWithinAt_iff_continuousAt_domRestrict _ (mem_of_mem_nhds hu)]
  let l := fun z : U => fun x => w (chord z.val.1.1 z.val.1.2 z.val.2 x) *
    (z.val.1.2 - z.val.1.1)
  have con : Continuous (fun z : U => ∫ x in (0:ℝ)..1, l z x) := by
    apply segment
    rw [uIcc_of_le zero_le_one]
    apply ContinuousOn.mul _ (by fun_prop)
    exact hw.comp (f := fun z : U × ℝ => chord z.1.val.1.1 z.1.val.1.2 z.1.val.2 z.2)
      (by unfold chord; fun_prop) (fun z h => chord_in z.1.prop.1 z.1.prop.2.1 z.1.prop.2.2 h.2)
  exact con.continuousAt

def horizontalFlow (z : D) (u : ℂ) := (z.1 + u,z.2)

lemma primitive_line {a b t : ℂ} {x : ℝ} {f : D → ℂ} {v : ℂ}
    (h : HasDerivAt (f ∘ horizontalFlow (chord a b t x)) v 0) :
    HasDerivAt (f ∘ chord a b t) (v * (b-a)) x := by
  let k := fun y : ℝ => (↑(y-x):ℂ) * (b-a)
  have hk : HasDerivAt k (b-a) x := by
    simpa only [Complex.ofReal_one,one_mul] using
      (((hasDerivAt_id' x).sub_const x).ofReal_comp.mul_const (b-a))
  have h' : HasDerivAt (f ∘ horizontalFlow (chord a b t x)) v (k x) := by simpa [k] using h
  apply (h'.comp x hk).congr_of_eventuallyEq
  filter_upwards with y
  apply congrArg f
  apply Prod.ext
  · simp only [chord,horizontalFlow,k,Complex.ofReal_sub]
    ring
  · rfl

end JSP1045.Prym.Neck
#print axioms JSP1045.Prym.Neck.line_cont
