import JSP1045.PrymNearWindow
import JSP1045.PrymNearStrip

/-! Uniform windows along a path. All neighborhoods and radii are
chosen at a single central parameter, before choosing the path. -/
noncomputable section
namespace JSP1045.Prym.Near
open Set Filter Topology Metric Function
open OAI.NumberTheory.Transcendence Analytic
open scoped unitInterval

variable {X S B : Type} [TopologicalSpace X] [TopologicalSpace S] [TopologicalSpace B]
    {a : S → B} {t : S → ℂ} {p : X → S} {d : X → X} {x : X}
    {U : Set S} {δ : ℝ} {J : Ribbon a t} {γ : C(I,S)}

lemma compact_axes [Plots B] {ι : Type} [Fintype ι]
    {y : B} {f : B → ι → ℂ} (h : HolIsoAt f y)
    (L : Set B) (hl : L ∈ 𝓝 y) : ∃ K ∈ 𝓝 y, IsCompact K ∧ K ⊆ L := by
  obtain ⟨u,m,_⟩ := h.exists_chart
  let e := u.toOpenPartialHomeomorph
  have t := e.map_source m
  have k : Tendsto e.symm (𝓝 (e y)) (𝓝 y) := by
    simpa only [e.left_inv m] using (e.symm.continuousAt t).tendsto
  obtain ⟨r,hr,hk⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (e.open_target.mem_nhds t) (k hl))
  have hn := e.symm.image_mem_nhds t (closedBall_mem_nhds _ hr)
  rw [show e.symm (e y) = y from e.left_inv m] at hn
  exact ⟨_,hn,(isCompact_closedBall ..).image_of_continuousOn
    (e.symm.continuousOn.mono (hk.trans inter_subset_left)),image_subset_iff.mpr (hk.trans inter_subset_right)⟩

lemma RelativeChart.restricted (c : RelativeChart (a ∘ p) (t ∘ p) d x)
    (cd : Continuous d) (hi : Involutive d) (L : Set X) (hl : L ∈ 𝓝 x) :
    ∃ u : RelativeChart (a ∘ p) (t ∘ p) d x, u.e.source ⊆ L := by
  obtain ⟨V,s,o,m⟩ := mem_nhds_iff.mp hl
  have fix : d x = x :=
    c.e.injOn (c.deck _ c.mem).1 c.mem (by rw [(c.deck _ c.mem).2];exact Prod.ext rfl (by change (c.e x).2.swap = (c.e x).2;rw [c.zero];rfl))
  let e := c.e.restrOpen (V ∩ d ⁻¹' V) (o.inter (o.preimage cd))
  refine ⟨⟨e,⟨c.mem,m,show d x ∈ V by rwa [fix]⟩,c.zero,
    fun z hz => c.axis z hz.1,fun z hz => c.value z hz.1,?_⟩,fun z hz => s hz.2.1⟩
  intro z hz
  exact ⟨⟨(c.deck _ hz.1).1,hz.2.2,show d (d z) ∈ V by rw [hi z];exact hz.2.1⟩,
    (c.deck _ hz.1).2⟩

structure Prepared (p : X → S) (a : S → B) (t : S → ℂ) (d : X → X) (x : X)
    (U : Set S) (δ : ℝ) where
  c : RelativeChart (a ∘ p) (t ∘ p) d x
  R : ℝ
  pos : 0 < R
  bound : R^2 ≤ δ
  V : Set B
  compact : IsCompact V
  near : a (p x) ∈ interior V
  room : V ×ˢ ball (0 : ℂ × ℂ) R ⊆ c.e.target
  covered : ∀ y ∈ c.e.source, p y ∈ U

lemma prepare (cp : Continuous p) (cd : Continuous d) (hi : Involutive d)
    (hc : ∀ L ∈ 𝓝 (a (p x)), ∃ V ∈ 𝓝 (a (p x)), IsCompact V ∧ V ⊆ L)
    (c : RelativeChart (a ∘ p) (t ∘ p) d x) (hu : U ∈ 𝓝 (p x)) (pos : 0 < δ)
    (L : Set X) (hl : L ∈ 𝓝 x) :
    ∃ m : Prepared p a t d x U δ, m.c.e.source ⊆ L := by
  obtain ⟨u,sub⟩ := c.restricted cd hi _ (inter_mem hl ((cp.tendsto x) hu))
  have z : (a (p x),0) ∈ u.e.target :=
    show _ from (Prod.ext (u.axis _ u.mem) u.zero : u.e x = (a (p x),0)) ▸ u.e.map_source u.mem
  obtain ⟨K,hk,T,ht,m⟩ := mem_nhds_prod_iff.mp (u.e.open_target.mem_nhds z)
  obtain ⟨r,hr,inside⟩ := Metric.mem_nhds_iff.mp ht
  obtain ⟨V,hv,k,n⟩ := hc K hk
  let R := min r (Real.sqrt δ)
  have hp : 0 < R := lt_min hr (Real.sqrt_pos.mpr pos)
  have bd : R^2 ≤ δ := (pow_le_pow_left₀ hp.le (min_le_right ..) 2).trans_eq (Real.sq_sqrt pos.le)
  exact ⟨⟨u,R,hp,bd,V,k,mem_interior_iff_mem_nhds.mpr hv,
    (Set.prod_mono n ((ball_subset_ball (min_le_left ..)).trans inside)).trans m,
    fun _ h => (sub h).2⟩,sub.trans inter_subset_left⟩

def Prepared.window (m : Prepared p a t d x U δ) (h : Coherent J U δ γ)
    (n : ∀ i, a (γ i) ∈ interior m.V) : Window p d J x := by
  have near (i) : J.q i ∈ interior m.V := by rw [h.axis];exact n _
  have bd : m.R^2 ≤ J.δ := m.bound.trans_eq h.1.symm
  refine ⟨m.c,m.R,m.pos,bd,m.V,m.compact,near,m.room,?_⟩
  intro i w hw
  have t' : (J.q i,w) ∈ m.c.e.target := m.room ⟨interior_subset (near i),hw⟩
  let z := m.c.e.symm (J.q i,w)
  have v : z ∈ m.c.e.source := m.c.e.map_target t'
  have eq : m.c.e z = (J.q i,w) := m.c.e.right_inv t'
  have q : a (p z) = J.q i := (m.c.axis _ v).symm.trans (congrArg Prod.fst eq)
  have u : t (p z) = w.1*w.2 := by change (t ∘ p) z = _;rw [m.c.value _ v,eq]
  have lt : ‖t (p z)‖ < δ := by
    have k : max ‖w.1‖ ‖w.2‖ < m.R := mem_ball_zero_iff.mp hw
    rw [u,norm_mul]
    apply lt_of_lt_of_le _ m.bound
    rw [pow_two]
    exact (mul_le_mul_of_nonneg_right (max_lt_iff.mp k).1.le (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_left (max_lt_iff.mp k).2 m.pos)
  exact (h.2.2 i (p z) (m.covered _ v) q lt).symm.trans (congrArg (fun r => J.j (i,r)) u)

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.prepare
#print axioms JSP1045.Prym.Near.Prepared.window
