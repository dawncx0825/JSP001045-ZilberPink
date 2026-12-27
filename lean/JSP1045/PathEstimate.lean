import JSP1045.UniformVariation
import OAI.NumberTheory.Transcendence.Curves.PathTopology
import OAI.NumberTheory.Transcendence.Geo.Betti.RelPath

/-! Path evaluation from short-distance estimates on a cocycle.
The radius of a neighborhood where the local estimate holds may be
arbitrarily small. Uniformity is required only of the Lipschitz bound. -/
noncomputable section
namespace JSP1045.PanelGrowth

open Set _root_.Topology
open scoped unitInterval
open OAI.NumberTheory.Transcendence Geo Betti

variable {T : Type} [SACoord T] {J : Type} [Fintype J]

theorem uniform_variation_fin {f : T × I → J → ℝ} (sf : SA univ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, Continuous (fun t => f (u,t)) →
      ∀ R, (∀ t j, |f (u,t) j| ≤ R) → ∀ (n : ℕ) (t : ℕ → I), Monotone t →
        ∑ i ∈ Finset.range n, ∑ j, |f (u,t (i+1)) j - f (u,t i) j| ≤ C * R := by
  choose B hb h using fun j => uniform_variation (sf.app j)
  refine ⟨∑ j, B j,Finset.sum_nonneg (fun j _ => hb j),fun u cu R hr n t ht => ?_⟩
  rw [Finset.sum_comm,Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => h j u ((continuous_apply j).comp cu) R (fun t => hr t j) n t ht

variable {X : Type} [TopologicalSpace X] {x y : X} {c : (cochain ℂ X).E 1}

lemma sum_subpath (p : Path x y) (hc : (cochain ℂ X).Cycle c) (t : ℕ → I) (n : ℕ) :
    ∑ i ∈ Finset.range n, pathEval (p.subpath (t i) (t (i+1))) c =
      pathEval (p.subpath (t 0) (t n)) c := by
  induction n with
  | zero => rw [Finset.sum_range_zero,Path.subpath_self,pathEval_refl hc]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,← pathEval_trans hc]
    exact pathEval_homotopic hc ⟨Path.Homotopy.subpathTransSubpath ..⟩

def LocalEval (p : Path x y) (coord : X → J → ℝ) (c : (cochain ℂ X).E 1) (K : ℝ) : Prop :=
  ∀ t, ∃ S : Set X, IsOpen S ∧ p t ∈ S ∧ ∀ ⦃a b⦄ (q : Path a b), range q ⊆ S →
    ‖pathEval q c‖ ≤ K * ∑ j, |coord b j - coord a j|

theorem uniform_pathEval {f : T × I → J → ℝ} (sf : SA univ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u (X : Type) [TopologicalSpace X] {x y : X}
        (p : Path x y) (coord : X → J → ℝ), Continuous coord →
        (∀ t, coord (p t) = f (u,t)) →
        ∀ (c : (cochain ℂ X).E 1), (cochain ℂ X).Cycle c →
        ∀ R K : ℝ, (∀ t j, |f (u,t) j| ≤ R) → 0 ≤ K → LocalEval p coord c K →
        ‖pathEval p c‖ ≤ K * (C * R) := by
  obtain ⟨C,hC,h⟩ := uniform_variation_fin sf
  refine ⟨C,hC,?_⟩
  intro u X _ x y p coord ccoord he c hc R K hr hk loc
  choose S so sp l using loc
  obtain ⟨t,h0,ht,⟨n,hn⟩,hS⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (fun t => (so t).preimage p.continuous)
    (fun t _ => Set.mem_iUnion.mpr ⟨t,sp t⟩)
  have hs : ∑ i ∈ Finset.range n, pathEval (p.subpath (t i) (t (i+1))) c = pathEval p c := by
    rw [sum_subpath p hc,h0,hn n le_rfl,Path.subpath_zero_one,pathEval_cast]
  have cf : Continuous (fun t => f (u,t)) := (ccoord.comp p.continuous).congr he
  rw [← hs]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (h u cf R hr n t ht) hk))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨a,ha⟩ := hS i
  have hs : range (p.subpath (t i) (t (i+1))) ⊆ S a := by
    rw [Path.range_subpath_of_le _ _ _ (ht i.le_succ)]
    exact image_subset_iff.mpr ha
  simpa only [he] using l a _ hs

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.uniform_pathEval
