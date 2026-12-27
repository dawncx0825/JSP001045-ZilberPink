import JSP1045.FrameInput

/-! A semialgebraic coefficient for the Lipschitz cost of a period matrix. -/
noncomputable section
namespace JSP1045.PanelGrowth.FrameInput

open Set _root_.Topology Filter Matrix
open OAI.NumberTheory.Transcendence Geo
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Jacobi.GrowthData

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n] {X : Panel 2 H n}
    (b : n → n → H.A →₀ H.A)

open Classical in
def inputs : Finset H.A :=
  sensors H ∪ Finset.univ.biUnion (fun k => Finset.univ.biUnion fun j =>
    (b k j).support ∪ (b k j).support.image (b k j))

omit [DecidableEq n] in
lemma input_bar : sensors H ⊆ inputs b := by
  classical
  exact Finset.subset_union_left

omit [DecidableEq n] in
lemma input_pair (k j) {a} (ha : a ∈ (b k j).support) :
    a ∈ inputs b ∧ b k j a ∈ inputs b := by
  classical
  have h : (b k j).support ∪ (b k j).support.image (b k j) ⊆ inputs b := by
    intro x hx
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hx⟩⟩)
  exact ⟨h (Finset.mem_union_left _ ha),h (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha))⟩

def cost (y : H.Pt) (j : n) :=
  2 + ∑ k, ∑ a ∈ (b k j).support, (‖y (b k j a)‖ + 2) * 2

omit [DecidableEq n] in
lemma cost_sa (j : n) : SA univ (fun y => cost b y j) := by
  have hs (a : H.A) : SA univ (fun y : H.Pt => y a) := air_iff.mp SA.self a
  unfold cost
  sadef

omit [DecidableEq n] in
lemma cost_pos (j : n) (y : H.Pt) : 0 < cost b y j := by unfold cost; positivity

set_option maxHeartbeats 550000 in
lemma entry_cost (s : H.Mark) (y : H.Pt)
    (h : ∀ i, |coord (inputs b) (H.loc s) i - coord (inputs b) y i| ≤ 1)
    (i j : n) (u v : H.Mark)
    (hr : ‖((X.P v).val i j - linearStep X b s v i j) -
      ((X.P u).val i j - linearStep X b s u i j)‖ ≤ ‖bar H (H.loc v) - bar H (H.loc u)‖) :
    |‖(X.P v).val i j‖ - ‖(X.P u).val i j‖| ≤ cost b y j * frameSize X.P s *
      gap (inputs b) (H.loc v) (H.loc u) := by
  let D := gap (inputs b) (H.loc v) (H.loc u)
  have d : 0 ≤ D := gap_nonneg _ _ _
  have e := one_frame X.P s
  have r : 0 ≤ frameSize X.P s := zero_le_one.trans e
  apply le_trans (abs_norm_sub_norm_le _ _)
  have a := hr.trans (bar_le _ (input_bar b) _ _)
  rw [sub_sub_sub_comm] at a
  apply (sub_le_iff_le_add.mp (norm_sub_norm_le _ _)).trans
  unfold cost
  rw [add_mul,add_mul]
  refine add_le_add (a.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) e) d)) ?_
  unfold linearStep
  rw [← Finset.sum_sub_distrib,Finset.sum_mul,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [← mul_sub,norm_mul,← Finset.sum_sub_distrib, mul_comm _ (frameSize _ _),mul_assoc]
  refine mul_le_mul (entry_frame _ _ _ _) ((norm_sum_le _ _).trans ?_) (norm_nonneg _) r
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a ha => ?_
  obtain ⟨ha,hc⟩ := input_pair b k j ha
  rw [← mul_sub,norm_mul,mul_assoc]
  exact mul_le_mul (coord_close _ h hc) (coord_le _ ha _ _) (norm_nonneg _) (by positivity)

end JSP1045.PanelGrowth.FrameInput
