module
public import OAI.NumberTheory.Transcendence.Geo.SA.Triangulate
public import Mathlib.Topology.Baire.Lemmas
import OAI.NumberTheory.Transcendence.Eff.QE

/-! Generic continuity for maps with semialgebraic distance comparisons,
including maps into spaces of continuous paths. -/
@[expose] public noncomputable section
namespace JSP1045.PanelGrowth

open Set Topology Filter Metric
open OAI.NumberTheory.Transcendence Geo

variable {D : Type} [Fintype D] {Y : Type} [PseudoMetricSpace Y]

local notation "X" => D → ℝ

def TameDist (F : (X) → Y) : Prop :=
  SA univ (fun z : (X) × (X) × ℝ => dist (F z.1) (F z.2.1) < z.2.2)

omit [Fintype D] in
private lemma test_generic {T : Type} [TopologicalSpace T] {g : T → ℝ} (hg : Continuous g) :
    ∀ᶠ t in residual T, ∀ᶠ u in 𝓝 t, 0 < g u ↔ 0 < g t := by
  let A := {x | g x ≤ 0}
  have h : IsClosed A := isClosed_le hg continuous_const
  have d : Dense (frontier A)ᶜ := by
    rw [dense_iff_closure_eq,closure_compl,interior_frontier h,compl_empty]
  filter_upwards [residual_of_dense_open isClosed_frontier.isOpen_compl d] with t ht
  rcases lt_or_ge 0 (g t) with e|e
  · filter_upwards [hg.continuousAt (lt_mem_nhds e)] with u hu
    exact iff_of_true hu e
  · have he : t ∈ interior A := (mem_interior_iff_notMem_frontier (show t ∈ A from e)).mpr ht
    filter_upwards [mem_interior_iff_mem_nhds.mp he] with u hu
    exact iff_of_false (not_lt.mpr hu) (not_lt.mpr e)

private lemma sa_generic (S : Set (X)) {q : (X) → Prop} (hq : SA univ q) :
    ∀ᶠ t : S in residual S, ∀ᶠ u : S in 𝓝 t, q u.val ↔ q t.val := by
  have : SA.QE := @Effective.DNF.assemblyStepQE Effective.EffQE.assemblyStep
  let e := RingHom.id ℝ
  obtain ⟨s,hs⟩ := (hq.qf_of_mem (e := e) (fun x _ => ⟨x,rfl⟩)).tests
  have h (p : s) :
      ∀ᶠ t : S in residual S, ∀ᶠ u : S in 𝓝 t, 0 < p.val.eval₂ e u.val ↔ 0 < p.val.eval₂ e t.val := by
    apply test_generic
    simp only [MvPolynomial.eval₂_eq]
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_finsetProd _ (fun j _ => ((continuous_apply j).comp continuous_subtype_val).pow _))
  filter_upwards [eventually_all.mpr h] with t ht
  filter_upwards [eventually_all.mpr ht] with u hu
  exact hs _ _ (fun p hp => hu ⟨p,hp⟩)

theorem TameDist.generic [SecondCountableTopology Y]
    {F : (X) → Y} (hf : TameDist F) (S : Set (X)) :
    ∀ᶠ x : S in residual S, ContinuousAt (fun y : S => F y.val) x := by
  obtain ⟨V,hV,dV⟩ := TopologicalSpace.exists_countable_dense (range F)
  have := hV.to_subtype
  have h (y : V) (n : ℕ) :
      ∀ᶠ t : S in residual S, ∀ᶠ u : S in 𝓝 t,
        dist (F u.val) y.val.val < (1:ℝ)/(n+1) ↔ dist (F t.val) y.val.val < (1:ℝ)/(n+1) := by
    obtain ⟨z,hz⟩ := y.val.prop
    rw [← hz]
    exact sa_generic S (q := fun x => dist (F x) (F z) < (1:ℝ)/(n+1))
      (hf.comp (f := fun x => (x,z,(1:ℝ)/(n+1))) (by sadef))
  have h0 : ∀ᶠ t : S in residual S, ∀ (y : V) (n : ℕ), ∀ᶠ u : S in 𝓝 t,
      dist (F u.val) y.val.val < (1:ℝ)/(n+1) ↔ dist (F t.val) y.val.val < (1:ℝ)/(n+1) := by
    simp only [eventually_countable_forall]
    exact h
  filter_upwards [h0] with t ht
  apply Metric.continuousAt_iff'.mpr
  intro ε e
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (half_pos e)
  obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp (dV ⟨F t.val,mem_range_self _⟩)
    ((1:ℝ)/(n+1)) (by positivity)
  change dist (F t.val) y.val < _ at hd
  filter_upwards [ht ⟨y,hy⟩ n] with u hu
  exact (dist_triangle_right _ _ _).trans_lt ((add_lt_add ((hu.mpr hd).trans hn)
    (hd.trans hn)).trans_eq (add_halves ε))

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.TameDist.generic
