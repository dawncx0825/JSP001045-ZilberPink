import JSP1045.PrymNearCorners

/-! Cutting away small open bidisks does not create a new singular
point over zero, even on the real boundary of the remaining space. -/
noncomputable section
namespace JSP1045.Prym.Near
open Set Function Filter Topology Metric
open OAI.NumberTheory.Transcendence Betti MumfordTate.M

variable {X : Type} [TopologicalSpace X] {p : C(X,ℂ)} {d : C(X,X)} {x : X} {D N : Set X}

lemma move_left {z : ℂ × ℂ} (hz : z.1 ≠ 0) (a : ℝ) :
    CanMove (fun w : ℂ × ℂ => w.1*w.2) {w | a ≤ ‖w.1‖} z := by
  apply CanMove.iff_exists.mpr
  refine ⟨fun t => (t.1.1,t.2/t.1.1),?_⟩
  filter_upwards [(continuousAt_fst.fst.eventually_ne hz)] with w hw
  refine ⟨continuousAt_fst.fst.prodMk (continuousAt_snd.div continuousAt_fst.fst hw),
    mul_div_cancel₀ _ hw,Iff.rfl,fun e => Prod.ext rfl ?_⟩
  exact (div_eq_iff hw).mpr (e.trans (mul_comm ..))

lemma move_right {z : ℂ × ℂ} (hz : z.2 ≠ 0) (a : ℝ) :
    CanMove (fun w : ℂ × ℂ => w.1*w.2) {w | a ≤ ‖w.2‖} z := by
  apply CanMove.iff_exists.mpr
  refine ⟨fun t => (t.2/t.1.2,t.1.2),?_⟩
  filter_upwards [(continuousAt_fst.snd.eventually_ne hz)] with w hw
  refine ⟨(continuousAt_snd.div continuousAt_fst.snd hw).prodMk continuousAt_fst.snd,
    div_mul_cancel₀ _ hw,Iff.rfl,fun e => Prod.ext ?_ rfl⟩
  exact (div_eq_iff hw).mpr e

namespace Corners

variable (C : Corners p d D N)

def A := (⋃ i, (C.c i).inner)ᶜ
def E := (⋃ i, (C.c i).rim)ᶜ
lemma closed : IsClosed C.A := (isOpen_iUnion fun i => (C.c i).open_inner).isClosed_compl
lemma avoids : Disjoint C.A D := disjoint_left.mpr fun _ h m =>
  h (mem_iUnion.mpr ⟨⟨_,m⟩,(C.c ⟨_,m⟩).inner_mem⟩)
lemma invariant (hd : Involutive d) : MapsTo d C.A C.A := by
  intro z hz hw
  obtain ⟨i,hi⟩ := mem_iUnion.mp hw
  exact hz (mem_iUnion.mpr ⟨i,(hd z) ▸ (C.c i).swap_inner hi⟩)

lemma criterion (i : D) {z} (hz : z ∈ (C.c i).outer) :
    z ∈ C.A ↔ (C.c i).a ≤ ‖((C.c i).e z).1‖ ∨ (C.c i).a ≤ ‖((C.c i).e z).2‖ := by
  have h : z ∈ C.A ↔ z ∉ (C.c i).inner := by
    refine ⟨fun m n => m (mem_iUnion.mpr ⟨i,n⟩),?_⟩
    intro n m
    obtain ⟨k,hk⟩ := mem_iUnion.mp m
    by_cases e : i = k
    · exact n (e.symm ▸ hk)
    exact disjoint_left.mp (C.sep e) hz ((C.c k).inner_outer hk)
  rw [h,Corner.inner,mem_inter_iff,and_iff_right hz.1,mem_preimage,
    mem_ball_zero_iff,Prod.norm_def,not_lt,le_max_iff]

lemma movable (i : D) {z} (hz : z ∈ (C.c i).outer) (a : z ∈ C.A) (e : p z = 0) :
    CanMove p C.A z := by
  let c := C.c i
  have ne : ‖(c.e z).1‖ ≥ c.a ∨ ‖(c.e z).2‖ ≥ c.a := (C.criterion i hz).mp a
  have nz : (c.e z).1 * (c.e z).2 = 0 := ((c.chart z hz.1).1).symm.trans e
  have ev := c.open_outer.eventually_mem hz
  rcases ne with l|r
  · have nn := norm_pos_iff.mp (c.positive.trans_le l)
    have m : ‖(c.e z).2‖ < c.a := by rw [(mul_eq_zero.mp nz).resolve_left nn,norm_zero]; exact c.positive
    apply CanMove.of_chart c.e hz.1 (move_left nn c.a)
    filter_upwards [ev,(c.e.continuousAt hz.1).snd.norm.eventually (gt_mem_nhds m)] with y hy lt
    exact ⟨(c.chart y hy.1).1.symm,((C.criterion i hy).trans (or_iff_left (not_le.mpr lt))).symm⟩
  · have nn := norm_pos_iff.mp (c.positive.trans_le r)
    have m : ‖(c.e z).1‖ < c.a := by rw [(mul_eq_zero.mp nz).resolve_right nn,norm_zero]; exact c.positive
    apply CanMove.of_chart c.e hz.1 (move_right nn c.a)
    filter_upwards [ev,(c.e.continuousAt hz.1).fst.norm.eventually (gt_mem_nhds m)] with y hy lt
    exact ⟨(c.chart y hy.1).1.symm,((C.criterion i hy).trans (or_iff_right (not_le.mpr lt))).symm⟩

variable [T2Space X]

lemma cover (z) : z ∈ interior C.A ∨ ∃ i, z ∈ (C.c i).outer := by
  have := C.fin.to_subtype
  have op : IsOpen C.E := (isClosed_iUnion_of_finite fun i =>
    (C.c i).compact_rim.isClosed).isOpen_compl
  have sub : C.E ⊆ C.A := compl_subset_compl.mpr (iUnion_mono fun i => (C.c i).inner_rim)
  by_cases h : z ∈ C.E
  · exact .inl (interior_mono sub (op.interior_eq.symm ▸ h))
  obtain ⟨i,hi⟩ := mem_iUnion.mp (not_not.mp h)
  exact .inr ⟨i,(C.c i).rim_outer hi⟩

abbrev clock := p.comp (subVal C.A)

theorem nodal (h : Nodal p N) : Nodal C.clock (subVal C.A ⁻¹' N) := by
  apply h.cut C.closed
  · intro z a e n
    rcases C.cover z with o|⟨i,m⟩
    · apply (h.move z e n).compl.congr (f' := p) .rfl
      filter_upwards [mem_interior_iff_mem_nhds.mp o] with y hy
      exact iff_of_true (by simp) hy
    · exact C.movable i m a e
  · intro z a m
    rcases C.cover z with o|⟨i,w⟩
    · exact mem_interior_iff_mem_nhds.mp o
    · exact False.elim (disjoint_left.mp C.avoids a ((C.only i z w m).symm ▸ i.prop))

end Corners
end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.Corners.nodal
