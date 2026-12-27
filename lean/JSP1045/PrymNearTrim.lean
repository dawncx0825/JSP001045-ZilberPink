import JSP1045.PrymNearTrack

/-! A common smaller system of cuts, with unchanged local charts
for one of the two initial systems. -/
noncomputable section
namespace JSP1045.Prym.Near
open Set Function Filter Topology Metric
open OAI.NumberTheory.Transcendence Betti MumfordTate.M

variable {X : Type} [TopologicalSpace X] {p : C(X,ℂ)} {d : C(X,X)}
    {D N : Set X} {x : X}

namespace Corner

variable (c : Corner p d x)

lemma trim (W : Set X) (hw : W ∈ 𝓝 x) :
    ∃ k : Corner p d x, k.e = c.e ∧ k.R < c.R ∧ k.inner ⊆ W := by
  have t : Tendsto c.e.symm (𝓝 0) (𝓝 x) := by
    rw [← c.zero]
    simpa only [c.e.left_inv c.mem] using (c.e.symm.continuousAt (c.e.map_source c.mem)).tendsto
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (t hw)
  let s := min r c.a
  have hs : 0 < s := lt_min hr c.positive
  have h : s < c.R := (min_le_right ..).trans_lt c.lt
  let k : Corner p d x := {c with R := s, pos := hs,room := (ball_subset_ball h.le).trans c.room}
  refine ⟨k,rfl,h,fun y hy => ?_⟩
  have l : c.e y ∈ ball 0 r :=
    ball_subset_ball (k.lt.le.trans (min_le_left _ _)) hy.2
  exact c.e.left_inv hy.1 ▸ (show c.e.symm (c.e y) ∈ W from sub l)

lemma trim_outer {k : Corner p d x} (e : k.e = c.e) (l : k.R < c.R) :
    k.outer ⊆ c.outer := by
  rw [outer,outer,e]
  exact inter_subset_inter_right _ (preimage_mono (ball_subset_ball l.le))

end Corner

namespace Corners
variable (C K : Corners p d D N)

structure Refines (L C : Corners p d D N) : Prop where
  chart : ∀ i, (L.c i).e = (C.c i).e
  lt : ∀ i, (L.c i).R < (C.c i).R

lemma common :
    ∃ L : Corners p d D N, L.Refines C ∧ K.A ⊆ L.A := by
  choose c e r sub using fun i : D => (C.c i).trim _ ((K.c i).open_inner.mem_nhds (K.c i).inner_mem)
  have m (i) := (C.c i).trim_outer (e i) (r i)
  let L : Corners p d D N := ⟨C.fin,C.sub,c,
    fun i k ne => (C.sep ne).mono (m i) (m k),
    fun i y h n => C.only i y (m i h) n⟩
  exact ⟨L,⟨e,r⟩,compl_subset_compl.mpr (iUnion_mono sub)⟩

namespace Refines
variable {C} {L : Corners p d D N} (h : L.Refines C)
include h

lemma lt_a (i) : (L.c i).a < (C.c i).a := div_lt_div_of_pos_right (h.lt i) (by norm_num : (0:ℝ)<2)

lemma smaller : C.A ⊆ L.A := by
  apply compl_subset_compl.mpr
  apply iUnion_mono
  intro i
  rw [Corner.inner,Corner.inner,h.chart]
  exact inter_subset_inter_right _ (preimage_mono (ball_subset_ball (h.lt_a i).le))

lemma inside (i : D) {z} (hz : z ∈ (C.c i).outer) :
    z ∈ L.A ↔ (L.c i).a ≤ ‖((C.c i).e z).1‖ ∨ (L.c i).a ≤ ‖((C.c i).e z).2‖ := by
  have w : z ∈ L.A ↔ z ∉ (L.c i).inner := by
    refine ⟨fun m n => m (mem_iUnion.mpr ⟨i,n⟩),?_⟩
    intro n m
    obtain ⟨k,hk⟩ := mem_iUnion.mp m
    by_cases e : i = k
    · exact n (e.symm ▸ hk)
    exact disjoint_left.mp (C.sep e) hz
      ((C.c k).trim_outer (h.chart k) (h.lt k) ((L.c k).inner_outer hk))
  rw [w,Corner.inner,h.chart,mem_inter_iff,and_iff_right hz.1,mem_preimage,
    mem_ball_zero_iff,Prod.norm_def,not_lt,le_max_iff]

end Refines
end Corners
end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.Corners.common
#print axioms JSP1045.Prym.Near.Corners.Refines.inside
