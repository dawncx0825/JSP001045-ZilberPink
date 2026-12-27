import JSP1045.LocalGrowth
import OAI.NumberTheory.Transcendence.Geo.SA.Topology

/-! Semialgebraic choice of bounds over compact path images. The
function chosen on the parameter domain need not be continuous. -/
noncomputable section
namespace JSP1045.PanelGrowth

open Set _root_.Topology Filter
open scoped unitInterval
open OAI.NumberTheory.Transcendence Geo

variable {S T : Type} [SACoord S] [SACoord T] [TopologicalSpace T]

theorem sa_bound {R : S × ℝ → Prop} (sr : SA univ R)
    (ex : ∀ s, ∃ k, R (s,k))
    (mono : ∀ {s : S} {u v : ℝ}, u ≤ v → R (s,u) → R (s,v)) :
    ∃ K : S → ℝ, SA univ K ∧ ∀ s, R (s,K s) := by
  let V (s) := {k | R (s,k) ∧ 0 ≤ k}
  let f (s) := sInf (V s)
  have g (s) : IsGLB (V s) (f s) := by
    obtain ⟨k,hk⟩ := ex s
    exact isGLB_csInf ⟨_,mono (le_max_left _ _) hk,le_max_right _ _⟩ ⟨0,fun _ h => h.2⟩
  have sf : SA univ f := by
    have d : SA univ (fun z : S × ℝ =>
        (∀ y, R (z.1,y) ∧ 0 ≤ y → z.2 ≤ y) ∧
        (∀ k, (∀ y, R (z.1,y) ∧ 0 ≤ y → k ≤ y) → k ≤ z.2)) := by sadef
    change SA _ (fun z : S × ℝ => IsGLB (V z.1) z.2) at d
    exact SA.graph_iff.mpr (d.congr' fun ⟨x,y⟩ =>
      ⟨fun h => (g x).unique h, fun e => e ▸ g x⟩)
  refine ⟨fun s => f s + 1,by sadef,fun s => ?_⟩
  obtain ⟨k,hk,l⟩ := (g s).exists_between (lt_add_one _)
  exact mono l.2.le hk.1

variable {R : T × ℝ → Prop}

theorem LocalCost.path_bound (h : LocalCost R) {f : S × I → T} (sf : SA univ f)
    (c : ∀ s, Continuous (fun t => f (s,t))) :
    ∃ K : S → ℝ, SA univ K ∧ ∀ s t, R (f (s,t),K s) := by
  have sr := h.sa
  refine sa_bound (R := fun z => ∀ t, R (f (z.1,t),z.2)) (by sadef) ?_
    (fun l m t => h.monotone l (m t))
  intro s
  suffices ∀ᶠ k in atTop, ∀ x ∈ range (fun t => f (s,t)), R (x,k) from
    this.exists.imp fun _ e t => e _ (mem_range_self t)
  refine (isCompact_range (c s)).induction_on (p := fun U => ∀ᶠ k in atTop, ∀ x ∈ U, R (x,k))
    (by simp)
    (fun _ _ g l => l.mono fun _ a x m => a x (g m))
    (fun _ _ a b => (a.and b).mono fun _ w x m => m.elim (w.1 x) (w.2 x))
    (fun x _ => ?_)
  obtain ⟨u,p⟩ := h.near x
  exact ⟨_,nhdsWithin_le_nhds p,(eventually_ge_atTop u).mono fun _ l _ a => h.monotone l a⟩

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.LocalCost.path_bound
