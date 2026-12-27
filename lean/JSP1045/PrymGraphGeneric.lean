import JSP1045.PrymPolarClear
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SpreadDescent.GenericPaths
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.AnalyticCoordinates
import Mathlib.Topology.Separation.Lemmas
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Starting from an injective evaluation, each analytic disk has only
countably many exceptional parameters. A continuous map taking countably
many values on the generic points is therefore constant along the disk. -/
noncomputable section
set_option maxHeartbeats 300000
namespace JSP1045.Prym.Graph
open Set Filter Topology Function Metric OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
variable {T : Hall} {D : Type} [MetricSpace D]
    {p : ℂ → T.Mark} {r : ℝ}

private lemma zeros (hr : 0 < r) {f : ℂ → ℂ} (an : AnalyticOnNhd ℂ f (ball 0 r))
    (ne : f 0 ≠ 0) : {z ∈ ball 0 r | f z = 0}.Countable := by
  apply (isLindelof_iff_lindelofSpace.mpr inferInstance).countable_of_isDiscrete
  rw [isDiscrete_iff_nhdsNE]
  intro x hx
  rw [inf_principal_eq_bot]
  by_contra h
  refine ne (an.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball ..).isPreconnected hx.1 ?_ (mem_ball_self hr))
  intro e
  apply h
  filter_upwards [e] with z ez hz
  exact ez hz.2

lemma bad (hr : 0 < r) (gp : ∀ z ∈ ball 0 r, Glass p z)
    (ip : Injective (T.eval (p 0))) :
    {z ∈ ball 0 r | ¬Injective (T.eval (p z))}.Countable := by
  letI := Polar.countable T
  let B (a : {a : T.A // a ≠ 0}) := {z ∈ ball 0 r | T.eval (p z) a = 0}
  have c (a) : (B a).Countable :=
    zeros hr (f := fun z => T.eval (p z) a) (fun z hz => (gp z hz).hol _)
      ((map_ne_zero_iff _ ip).mpr a.prop)
  apply (countable_iUnion c).mono
  rintro z ⟨hz,n⟩
  rw [injective_iff_map_eq_zero] at n
  push Not at n
  obtain ⟨a,ha,ne⟩ := n
  exact mem_iUnion.mpr ⟨⟨a,ne⟩,hz,ha⟩

theorem disk_const (hr : 1 < r) (gp : ∀ z ∈ ball 0 r, Glass p z)
    (ip : Injective (T.eval (p 0))) {F : T.Mark → D} (c : Continuous F)
    {A : Set D} (ha : A.Countable) (g : ∀ s, Injective (T.eval s) → F s ∈ A) :
    F (p 0) = F (p 1) := by
  have h := zero_lt_one.trans hr
  have ic : ((F ∘ p) '' ball 0 r).Countable := by
    apply (ha.union ((bad h gp ip).image (F ∘ p))).mono
    rintro _ ⟨z,hz,rfl⟩
    by_cases q : Injective (T.eval (p z))
    · exact Or.inl (g _ q)
    · exact Or.inr ⟨z,⟨hz,q⟩,rfl⟩
  have e := ic.isTotallyDisconnected _ Subset.rfl
    ((convex_ball (0 : ℂ) r).isPreconnected.image _ (fun z hz =>
      (c.continuousAt.comp (gp z hz).cont).continuousWithinAt))
  exact e ⟨0,mem_ball_self h,rfl⟩ ⟨1,by simpa using hr,rfl⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.disk_const
