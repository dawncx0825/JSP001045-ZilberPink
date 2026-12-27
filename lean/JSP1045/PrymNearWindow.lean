import JSP1045.PrymNearShift

/-! Relative bidisks with a uniform outer radius and all smaller
axis values in a compact neighborhood. -/
noncomputable section
namespace JSP1045.Prym.Near
open Set Filter Topology Metric Function
open OAI.NumberTheory.Transcendence Betti MumfordTate.M
open scoped unitInterval

variable {X S B : Type} [TopologicalSpace X] [TopologicalSpace S] [TopologicalSpace B]
    {a : S → B} {t : S → ℂ} {p : X → S} {d : X → X} {x : X} {J : Ribbon a t}

structure Window (p : X → S) (d : X → X) (J : Ribbon a t) (x : X) where
  c : RelativeChart (a ∘ p) (t ∘ p) d x
  R : ℝ
  pos : 0 < R
  bound : R^2 ≤ J.δ
  V : Set B
  compact : IsCompact V
  near : ∀ i, J.q i ∈ interior V
  room : V ×ˢ ball (0 : ℂ × ℂ) R ⊆ c.e.target
  level : ∀ i w, w ∈ ball (0 : ℂ × ℂ) R → p (c.e.symm (J.q i,w)) = J.j (i,w.1*w.2)

namespace Window
variable (W : Window p d J x)

def inner := {z : X | z ∈ W.c.e.source ∧ (W.c.e z).1 ∈ interior W.V ∧
  (W.c.e z).2 ∈ ball 0 (W.R / 2)}

def rim := W.c.e.symm '' (W.V ×ˢ closedBall 0 (W.R/2))

lemma open_inner : IsOpen W.inner :=
  W.c.e.isOpen_inter_preimage (isOpen_interior.prod isOpen_ball)

lemma room' {i : I} {w} (hw : w ∈ ball (0 : ℂ × ℂ) W.R) :
    (J.q i,w) ∈ W.c.e.target := W.room ⟨interior_subset (W.near i),hw⟩

lemma rim_room : W.V ×ˢ closedBall (0 : ℂ × ℂ) (W.R / 2) ⊆ W.c.e.target :=
  (Set.prod_mono Subset.rfl (closedBall_subset_ball (half_lt_self W.pos))).trans W.room

lemma rim_source : W.rim ⊆ W.c.e.source := by
  rintro _ ⟨w,m,rfl⟩
  exact W.c.e.map_target (W.rim_room m)

lemma compact_rim : IsCompact W.rim :=
  (W.compact.prod (isCompact_closedBall _ _)).image_of_continuousOn
    (W.c.e.symm.continuousOn.mono W.rim_room)

lemma inner_rim : W.inner ⊆ W.rim :=
  fun z hz => ⟨W.c.e z,⟨interior_subset hz.2.1,ball_subset_closedBall hz.2.2⟩,W.c.e.left_inv hz.1⟩

lemma bound_time {w : ℂ × ℂ} (h : w ∈ ball 0 W.R) : ‖w.1*w.2‖ < J.δ := by
  have a : max ‖w.1‖ ‖w.2‖ < W.R := mem_ball_zero_iff.mp h
  rw [norm_mul]
  apply lt_of_lt_of_le _ W.bound
  rw [pow_two]
  exact (mul_le_mul_of_nonneg_right (max_lt_iff.mp a).1.le (norm_nonneg _)).trans_lt    (mul_lt_mul_of_pos_left (max_lt_iff.mp a).2 W.pos)

lemma open_condition {y} (m : y ∈ W.c.e.source) {i : I}
    (h : (a ∘ p) y = J.q i) :
    ∀ᶠ z in 𝓝 (y,(0 : ℂ)), z.1 ∈ W.c.e.source ∧
      (W.c.e z.1).1 ∈ interior W.V ∧ ‖z.2‖ < J.δ := by
  have n : (W.c.e y).1 ∈ interior W.V := by rw [W.c.axis _ m,h]; exact W.near i
  have u := (W.c.e.isOpen_inter_preimage (isOpen_interior.preimage
    (show Continuous (fun z : B × (ℂ × ℂ) => z.1) from continuous_fst))).mem_nhds (show y ∈ _ from ⟨m,n⟩)
  filter_upwards [(continuous_fst.tendsto (y,(0 : ℂ))) u,
    (continuous_snd.tendsto (y,(0 : ℂ))) (ball_mem_nhds _ J.pos)] with z hz ht
  exact ⟨hz.1,hz.2,mem_ball_zero_iff.mp ht⟩

end Window
end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.Window.open_condition
