import JSP1045.PrymNodePathCharts
import JSP1045.PrymNeckNumerator

/-! Projecting the last lifting disk of an axis homotopy. -/
noncomputable section
namespace JSP1045.Prym.Near.Vary
open Filter Topology
open OAI.NumberTheory.Transcendence Analytic
open scoped unitInterval
local notation "D" => ℂ × ℂ

structure LastAxis {X B : Type} (base : X → B) (q : ℂ × I → B)
    (T : D → X) (τ : D → ℂ) : Prop where
  hol : HolAt τ 0
  zero : τ 0 = 0
  dense : ∃ᶠ z in 𝓝 0, τ z ≠ 0
  project : ∀ᶠ z in 𝓝 0, base (T z) = q (τ z,1)

lemma along_diagonal {τ : D → ℂ} (h : ∀ t : ℂ, t ≠ 0 → τ (t,t) ≠ 0) :
    ∃ᶠ z in 𝓝 0, τ z ≠ 0 := by
  have e : Tendsto (fun t : ℂ => (t,t)) (𝓝[≠] 0) (𝓝 (0:D)) :=
    (tendsto_id.prodMk_nhds tendsto_id).mono_left nhdsWithin_le_nhds
  intro c
  obtain ⟨t,ht,hn⟩ := ((e.eventually c).and self_mem_nhdsWithin).exists
  exact ht (h t hn)

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    {p : C(X,ℂ)} {d : C(X,X)} {base : X → B} {q : ℂ × I → B} {x : X}

lemma last_parameter : Tendsto (fun z : D => (z,(1:I))) (𝓝 0) (𝓝 (0,1)) :=
  tendsto_id.prodMk_nhds tendsto_const_nhds

theorem StripChart.final_axis (c : StripChart p base q x) :
    LastAxis base q (c.lift 1) Prod.snd :=
  ⟨holAt_of_analyticAt analyticAt_snd,rfl,along_diagonal fun _ h => h,
    last_parameter.eventually (c.project 1)⟩

theorem BridgeChart.final_axis (c : BridgeChart p base q d x) :
    LastAxis base q (c.lift 1) Neck.time :=
  ⟨holAt_of_analyticAt Neck.time_mem.1,zero_mul _,along_diagonal fun _ h => mul_ne_zero h h,
    last_parameter.eventually (c.project 1)⟩

lemma BridgeChart.final_deck (c : BridgeChart p base q d x) :
    ∀ᶠ z in 𝓝 (0:D), c.lift 1 z.swap = d (c.lift 1 z) :=
  last_parameter.eventually (c.deck 1)

end JSP1045.Prym.Near.Vary
#print axioms JSP1045.Prym.Near.Vary.BridgeChart.final_axis
