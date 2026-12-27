import JSP1045.PrymNearSwap
import JSP1045.PrymNearSpec

/-! Swap-equivariant product charts with disjoint support and room
to cut out closed or open bidisks. -/
noncomputable section
namespace JSP1045.Prym.Near
open Set Function Filter Topology Metric
open OAI.NumberTheory.Transcendence Betti MumfordTate.M

variable {X : Type} [TopologicalSpace X] {p : C(X,ℂ)} {d : C(X,X)} {x : X} {D N : Set X}

structure Corner (p : C(X,ℂ)) (d : C(X,X)) (x : X) where
  e : OpenPartialHomeomorph X (ℂ × ℂ)
  mem : x ∈ e.source
  zero : e x = 0
  chart : ∀ z ∈ e.source, p z = (e z).1 * (e z).2 ∧ d z ∈ e.source ∧ e (d z) = (e z).swap
  R : ℝ
  pos : 0 < R
  room : ball (0 : ℂ × ℂ) R ⊆ e.target

namespace Corner
variable (c : Corner p d x)

def a := c.R/2
lemma positive : 0 < c.a := half_pos c.pos
lemma lt : c.a < c.R := half_lt_self c.pos

def outer := c.e.source ∩ c.e ⁻¹' ball 0 c.R
def inner := c.e.source ∩ c.e ⁻¹' ball 0 c.a
def rim := c.e.symm '' closedBall 0 c.a
lemma open_outer : IsOpen c.outer := c.e.isOpen_inter_preimage isOpen_ball
lemma open_inner : IsOpen c.inner := c.e.isOpen_inter_preimage isOpen_ball
lemma inner_mem : x ∈ c.inner := ⟨c.mem,by
  change c.e x ∈ ball _ _; rw [c.zero]; exact mem_ball_self c.positive⟩
lemma inner_rim : c.inner ⊆ c.rim := fun z hz =>
  ⟨c.e z,ball_subset_closedBall hz.2,c.e.left_inv hz.1⟩
lemma rim_outer : c.rim ⊆ c.outer := by
  rintro _ ⟨z,hz,rfl⟩
  have hz' := closedBall_subset_ball c.lt hz
  have t := c.room hz'
  exact ⟨c.e.map_target t,show c.e (c.e.symm z) ∈ ball _ _ by rw [c.e.right_inv t]; exact hz'⟩
lemma inner_outer : c.inner ⊆ c.outer := c.inner_rim.trans c.rim_outer
lemma outer_mem : x ∈ c.outer := c.inner_outer c.inner_mem
lemma compact_rim : IsCompact c.rim := (isCompact_closedBall _ _).image_of_continuousOn
  (c.e.symm.continuousOn.mono ((closedBall_subset_ball c.lt).trans c.room))

lemma swap_outer {z} (hz : z ∈ c.outer) : d z ∈ c.outer := by
  obtain ⟨-,a,b⟩ := c.chart z hz.1
  refine ⟨a,?_⟩
  change c.e (d z) ∈ ball _ _
  rw [b,mem_ball_zero_iff,Prod.norm_def,max_comm]
  exact mem_ball_zero_iff.mp hz.2

lemma swap_inner {z} (hz : z ∈ c.inner) : d z ∈ c.inner := by
  obtain ⟨-,a,b⟩ := c.chart z hz.1
  refine ⟨a,?_⟩
  change c.e (d z) ∈ ball _ _
  rw [b,mem_ball_zero_iff,Prod.norm_def,max_comm]
  exact mem_ball_zero_iff.mp hz.2

include c in
lemma fixed : d x = x := by
  obtain ⟨-,a,b⟩ := c.chart x c.mem
  exact c.e.injOn a c.mem (by rw [b,c.zero]; rfl)

end Corner

lemma SwapChart.inside (h : SwapChart p d x) (U : Set X) (hu : U ∈ 𝓝 x) :
    ∃ c : Corner p d x, c.outer ⊆ U := by
  obtain ⟨e,mem,z,chart⟩ := h
  have t : Tendsto e.symm (𝓝 0) (𝓝 x) := by
    rw [← z]
    simpa only [e.left_inv mem] using (e.symm.continuousAt (e.map_source mem)).tendsto
  obtain ⟨R,pos,room⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (e.open_target.mem_nhds (z ▸ e.map_source mem : 0 ∈ e.target)) (t hu))
  refine ⟨⟨e,mem,z,chart,R,pos,room.trans inter_subset_left⟩,?_⟩
  intro w hw
  exact (e.left_inv hw.1) ▸ (show e.symm (e w) ∈ U from (room hw.2).2)

structure Corners (p : C(X,ℂ)) (d : C(X,X)) (D N : Set X) where
  fin : D.Finite
  sub : D ⊆ N
  c : ∀ i : D, Corner p d i.val
  sep : Pairwise (fun i k => Disjoint (c i).outer (c k).outer)
  only : ∀ (i : D) z, z ∈ (c i).outer → z ∈ N → z = i.val

lemma corners [T2Space X] (n : N.Finite) (s : D ⊆ N) (h : ∀ x ∈ D, SwapChart p d x) :
    Nonempty (Corners p d D N) := by
  obtain ⟨U,o,l⟩ := n.t2_separation
  choose c sub using fun i : D => (h i i.prop).inside (U i) ((o i).2.mem_nhds (o i).1)
  refine ⟨⟨n.subset s,s,c,fun i k ne =>
    (l (s i.prop) (s k.prop) (fun e => ne (Subtype.ext e))).mono (sub i) (sub k),?_⟩⟩
  intro i z hz m
  by_contra ne
  exact disjoint_left.mp (l m (s i.prop) ne) (o z).1 (sub i hz)

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.corners
