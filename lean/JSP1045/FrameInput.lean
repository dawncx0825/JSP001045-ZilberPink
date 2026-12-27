import JSP1045.FrameLinear

/-! Real affine coordinates controlling a fixed matrix of differentials. -/
noncomputable section
namespace JSP1045.PanelGrowth

open Set _root_.Topology Filter Matrix
open OAI.NumberTheory.Transcendence Geo
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Jacobi.GrowthData

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n] {X : Panel 2 H n}

def frameSize (P : H.Mark → GL n ℂ) (s : H.Mark) :=
  1 + ∑ i, ∑ j, ‖(P s).val i j‖

lemma one_frame (P : H.Mark → GL n ℂ) (s : H.Mark) : 1 ≤ frameSize P s :=
  le_add_of_nonneg_right (by positivity)

lemma entry_frame (P : H.Mark → GL n ℂ) (s : H.Mark) (i j) :
    ‖(P s).val i j‖ ≤ frameSize P s := by
  apply le_trans _ (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1))
  exact (Finset.single_le_sum (f := fun j => ‖(P s).val i j‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, ‖(P s).val i j‖) (fun _ _ => by positivity) (Finset.mem_univ i))

namespace FrameInput

variable (S : Finset H.A)

def coord (x : H.Pt) (j : S × Bool) : ℝ :=
  if j.2 then (x j.1.val).re else (x j.1.val).im

lemma cont : Continuous (coord S) := by
  refine continuous_pi fun ⟨a,k⟩ => ?_
  cases k
  · exact Complex.continuous_im.comp (Sol.continuous_apply a.val)
  · exact Complex.continuous_re.comp (Sol.continuous_apply a.val)

lemma sa : SA univ (coord S) := by
  refine SA.pi fun ⟨a,k⟩ => ?_
  cases k
  · exact (air_iff.mp SA.self a.val).im
  · exact (air_iff.mp SA.self a.val).re

def gap (x y : H.Pt) := ∑ i, |coord S x i - coord S y i|

lemma gap_nonneg (x y) : 0 ≤ gap S x y := by unfold gap; positivity

lemma coord_le {a} (ha : a ∈ S) (x y : H.Pt) :
    ‖x a - y a‖ ≤ 2 * gap S x y := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im,two_mul]
  have h (i : S × Bool) : |coord S x i - coord S y i| ≤ gap S x y :=
    Finset.single_le_sum (f := fun j => |coord S x j - coord S y j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
  exact add_le_add (h (⟨a,ha⟩,true)) (h (⟨a,ha⟩,false))

lemma coord_close {x y : H.Pt} (h : ∀ i, |coord S x i - coord S y i| ≤ 1)
    {a} (ha : a ∈ S) : ‖x a‖ ≤ ‖y a‖ + 2 := by
  have k : ‖x a - y a‖ ≤ 1 + 1 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re,Complex.sub_im]
    exact add_le_add (h (⟨a,ha⟩,true)) (h (⟨a,ha⟩,false))
  linarith [norm_sub_norm_le (x a) (y a)]

lemma bar_le (h : sensors H ⊆ S) (x y : H.Pt) :
    ‖bar H x - bar H y‖ ≤ 2 * gap S x y :=
  (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (gap_nonneg S x y))).mpr
    fun j => coord_le S (h j.prop) x y

end FrameInput
end JSP1045.PanelGrowth
