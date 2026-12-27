import OAI.NumberTheory.Transcendence.Geo.SA.Scheme
import OAI.NumberTheory.Transcendence.Geo.SA.Arithmetic
import OAI.NumberTheory.Transcendence.Geo.SA.Calculus

/-! The germ of a continuous local inverse to a semialgebraic function
has a globally semialgebraic representative. -/
noncomputable section
namespace JSP1045.Prym
open OAI.NumberTheory.Transcendence Geo
open Filter Topology Set

theorem simple_inverse {X : Type} [TopologicalSpace X] [SACoord X] [SASpace univ X]
    {t : X → ℂ} {j : ℂ → X} {x : X} (ht : SA univ t)
    (hj : Continuous j) (e : j 0 = x)
    (l : ∀ᶠ y in 𝓝 x, j (t y) = y) (r : ∀ᶠ z in 𝓝 0, t (j z) = z) :
    ∃ f : ℂ → X, SA univ f ∧ j =ᶠ[𝓝 0] f := by
  classical
  obtain ⟨n,g,hg,eg⟩ := SASpace.exists_embedding univ X
  have h : {y | j (t y) = y} ∈ 𝓝 x := l
  rw [eg.nhds_eq_comap] at h
  obtain ⟨s,hs,sub⟩ := mem_comap.mp h
  obtain ⟨δ,hd,ds⟩ := Metric.mem_nhds_iff.mp hs
  have uniq (y : X) (hy : dist (g y) (g x) < δ) : j (t y) = y := sub (ds hy)
  have ev : ∀ᶠ z in 𝓝 (0:ℂ), dist (g (j z)) (g x) < δ := by
    have a : Tendsto (g ∘ j) (𝓝 0) (𝓝 (g x)) := by
      simpa only [Function.comp_apply,e] using (eg.continuous.comp hj).tendsto 0
    exact a (Metric.ball_mem_nhds _ hd)
  obtain ⟨ε,he,ss⟩ := Metric.mem_nhds_iff.mp (show {z | dist (g (j z)) (g x) < δ ∧
    t (j z) = z} ∈ 𝓝 (0:ℂ) from ev.and r)
  let f (z : ℂ) := if dist z 0 < ε then j z else x
  refine ⟨f,?_,?_⟩
  · refine SA.of_iff (fun z y => (dist z 0 < ε ∧ dist (g y) (g x) < δ ∧ t y = z) ∨
      (¬ dist z 0 < ε ∧ x = y)) (by sadef) ?_
    intro z y
    by_cases hz : dist z 0 < ε
    · have hy := ss (show z ∈ Metric.ball 0 ε from hz)
      simp only [f,ite_eq_left hz,hz,true_and,not_true_eq_false,false_and,or_false]
      constructor
      · rintro rfl
        exact hy
      · rintro ⟨u,rfl⟩
        exact uniq y u
    · simp only [f,ite_eq_right hz,hz,false_and,false_or,not_false_eq_true,true_and]
  · filter_upwards [Metric.ball_mem_nhds (0:ℂ) he] with z hz
    exact (ite_eq_left (show dist z 0 < ε from hz)).symm

end JSP1045.Prym
#print axioms JSP1045.Prym.simple_inverse
