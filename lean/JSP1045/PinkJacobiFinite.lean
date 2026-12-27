import JSP1045.PinkJacobiDisk

/-! Finite frames suffice to test algebraic dimension by one common jet
order per degree. -/
noncomputable section
namespace JSP1045.Jacobi
open JSP1045.PinkGrowth
open OAI.NumberTheory.Transcendence Analytic Filter Topology Set Metric
open OAI.AlgebraicGeometry.ZilberPink AG

variable {X I A : Type} [TopologicalSpace X] [Plots X] [Finite I] {d : ℕ}
    {D : Reduction X} {u : X → Option I → ℂ} {w : X → ℝ}
    {F : A → Cn d → Option I → ℂ} {M : ℝ}

theorem ControlData.compact_reach (h : ControlData D u w) (m : 0 ≤ M)
    (c : ∀ x ∈ D.K, Reach F M (weighted u w x)) {S : Set X} (k : IsCompact S) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ y ∈ S, Reach F L (weighted u w y) := by
  classical
  choose b hb e using h.local_reach m c
  obtain ⟨t,-,ht⟩ := k.elim_nhds_subcover
    (fun x => {y | Reach F (b x) (weighted u w y)}) (fun x _ => e x)
  refine ⟨∑ x ∈ t, b x,Finset.sum_nonneg fun x _ => hb x,fun y hy => ?_⟩
  obtain ⟨i,hi,g⟩ := mem_iUnion₂.mp (ht hy)
  exact reach_mono g (Finset.single_le_sum (f := b) (fun x _ => hb x) hi)

def patch (u : X → Option I → ℂ) : Set (I → ℂ) :=
  {y | ∃ x, u x none ≠ 0 ∧ ∀ i, u x (some i) = u x none * y i}

theorem ControlData.disk_dim [Fintype A] [Nonempty A] (h : ControlData D u w)
    (r : A → Disk (weighted u w) d) (cov : ∀ x ∈ D.K, ∃ a, (r a).covers x) :
    dimZ (patch u) ≤ d := by
  let f (a) := (r a).F
  let B := ∑ a, (r a).B
  have nn : 0 ≤ B := Finset.sum_nonneg fun i _ => (r i).pos
  have le (a : A) : (r a).B ≤ B := Finset.single_le_sum
    (f := fun i => (r i).B) (fun i _ => (r i).pos) (Finset.mem_univ a)
  have base (x) (hx : x ∈ D.K) : Reach f B (weighted u w x) := by
    obtain ⟨a,z,s,hz,hs,e⟩ := cov x hx
    rw [e]
    exact .localValue a z s hz (hs.trans (le a))
  let S := ⋃ a, (r a).g '' closedBall (0 : Cn d) 2
  have k : IsCompact S := isCompact_iUnion fun i =>
    (isCompact_closedBall ..).image_of_continuousOn
      (fun z hz => ((r i).cont z (by simpa using hz)).continuousWithinAt)
  obtain ⟨L,l,b⟩ := h.compact_reach nn base k
  obtain ⟨p,hp⟩ := pow_unbounded_of_one_lt (B*L) (by norm_num : (1:ℝ) < 2)
  refine frame_dim f (fun a i z hz => (((r a).hol z (by simpa using hz)).apply i).analyticAt)
    ?_ p ?_
  · rintro y ⟨x,n,e⟩
    obtain ⟨T,_,q⟩ := h.local_reach nn base x
    refine ⟨T,_,q.self_of_nhds,mul_ne_zero (Complex.ofReal_ne_zero.mpr (h.pos x).ne') n,?_⟩
    intro i
    simp only [weighted,Pi.smul_apply,smul_eq_mul,e,mul_assoc]
  · intro a z hz
    obtain ⟨s,hs,e⟩ := (r a).bound z hz
    have g : (r a).g z ∈ S := mem_iUnion.mpr ⟨a,z,by simpa using hz,rfl⟩
    change Reach f _ ((r a).F z)
    rw [e]
    exact (b _ g).scale _ ((mul_le_mul_of_nonneg_right (hs.trans (le a)) l).trans hp.le)

theorem ControlData.patch_dim (h : ControlData D u w) (k : Frames (weighted u w))
    (x₀ : X) (dm : ∀ x : X, HasDim x d) : dimZ (patch u) ≤ d := by
  classical
  choose r e using fun x => k.disk (dm x)
  obtain ⟨t,-,ht⟩ := D.compact.elim_nhds_subcover
    (fun x => {y | (r x).covers y}) (fun x _ => e x)
  let a := insert x₀ t
  have : Nonempty (↥a) := ⟨⟨x₀,Finset.mem_insert_self _ _⟩⟩
  apply h.disk_dim (fun i : a => r i.val)
  intro x hx
  obtain ⟨i,hi,g⟩ := mem_iUnion₂.mp (ht hx)
  exact ⟨⟨i,Finset.mem_insert_of_mem hi⟩,g⟩

end JSP1045.Jacobi
#print axioms JSP1045.Jacobi.ControlData.patch_dim
