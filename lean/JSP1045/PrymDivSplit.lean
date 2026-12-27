import JSP1045.PrymDivLocus
import JSP1045.PrymVanSplit

/-! Convert the links to the coordinates of the analytic pencil.
The only local inputs are the normal forms and the projection of
nodes to critical points of the time function. -/
noncomputable section
set_option maxHeartbeats 105000
namespace JSP1045.Prym.BranchSystem
open AlgebraicGeometry CategoryTheory Scheme Set Filter Topology
open OAI.NumberTheory.Transcendence Analytic MumfordTate.M.Pencil Betti
open DoubleCover

variable {X : SchFT ℂ} {L : X.X.Line} {s h : X.X.Raw} {W : BranchSystem L s h X.π}
    {u v : W.ι → ℂ} {i : W.ι}

abbrev splitGood (W : BranchSystem L s h X.π) {i : W.ι} (u v : W.ι → ℂ)
    (hi : v i ≠ 0) := (split i u v hi).symm ⁻¹' W.good

lemma path_split [Connectivity] [Smooth X.π] [IsProper X.π] (hd : ∀ x, X.π.rdim x = 1)
    (hi : v i ≠ 0) :
    PathConnectedSpace (W.splitGood u v hi) := by
  rw [← isPathConnected_iff_pathConnectedSpace,splitGood,← Homeomorph.image_eq_preimage_symm]
  exact (W.path_good hd).image (split i u v hi).continuous

lemma Linked.direction_good [Smooth X.π] [IsProper X.π] (p : W.Linked u v)
    (hd : ∀ x, X.π.rdim x = 1) (hi : v i ≠ 0) :
    W.splitGood u v hi ∈ 𝓝 (split i u v hi v) :=
  (W.open_good.preimage (split i u v hi).symm.continuous).mem_nhds
    (by rw [mem_preimage,Homeomorph.symm_apply_apply]; exact W.simple_good hd p.pole)

lemma Linked.split_links (p : W.Linked u v) (hi : v i ≠ 0)
    {x y : (W.away v).ratPt} (hx : x ∈ W.critical u v) (hy : y ∈ W.critical u v) :
    ∃ γ : Path ((0 : Side i),W.time u v x) (0,W.time u v y),
      ∃ r : ℝ, 0 < r ∧ ∀ t (z : ℂ), z ≠ 0 → ‖z‖ < r →
        ((γ t).1,(γ t).2 + z) ∈ W.splitGood u v hi := by
  obtain ⟨α,r,hr,ok⟩ := p.links x y hx hy
  let e := split i u v hi
  have eq (t) : (0,t) = e (u + t • v) := by
    apply e.symm.injective
    rw [Homeomorph.symm_apply_apply]
    exact split_line i u v hi t
  refine ⟨(α.map e.continuous).cast (eq _) (eq _),r,hr,?_⟩
  intro t z hz h
  change e.symm ((e (α t)).1,(e (α t)).2+z) ∈ W.good
  rw [split_translate,Homeomorph.symm_apply_apply]
  exact ok t z hz h

theorem Linked.isPencil {T : Type} [TopologicalSpace T] (p : W.Linked u v) (hi : v i ≠ 0)
    {f : T → Side i × ℂ} {N : Set (PB f 0)}
    (c : N → (W.away v).ratPt) (hc : Function.Injective c)
    (crit : ∀ z, c z ∈ W.critical u v)
    (clock : ∀ z, MumfordTate.M.Pencil.proj f 0 z.val = W.time u v (c z))
    (move : ∀ z : PB f 0, z ∉ N → CanMove (MumfordTate.M.Pencil.proj f 0) ∅ z)
    (morse : ∀ z : PB f 0, z ∈ N → MorseAt 2 (MumfordTate.M.Pencil.proj f 0) z) :
    IsPencil 2 f (W.splitGood u v hi) 0 N := by
  refine ⟨?_,move,morse,?_,?_,?_⟩
  · apply p.cofinite.subset
    intro t h
    change (split i u v hi).symm (0,t) ∉ W.good at h
    rwa [split_line] at h
  · intro x hx
    change (split i u v hi).symm (0,MumfordTate.M.Pencil.proj f 0 x) ∉ W.good
    rw [split_line,show MumfordTate.M.Pencil.proj f 0 x = _ from clock ⟨x,hx⟩]
    exact W.bad_time (crit _)
  · intro x hx y hy e
    have h : c ⟨x,hx⟩ = c ⟨y,hy⟩ := p.distinct (crit _) (crit _)
      ((clock ⟨x,hx⟩).symm.trans (e.trans (clock ⟨y,hy⟩)))
    exact congrArg Subtype.val (hc h)
  · intro x y hx hy
    rw [show MumfordTate.M.Pencil.proj f 0 x = _ from clock ⟨x,hx⟩,show MumfordTate.M.Pencil.proj f 0 y = _ from clock ⟨y,hy⟩]
    exact p.split_links hi (crit _) (crit _)

end JSP1045.Prym.BranchSystem
#print axioms JSP1045.Prym.BranchSystem.Linked.isPencil
