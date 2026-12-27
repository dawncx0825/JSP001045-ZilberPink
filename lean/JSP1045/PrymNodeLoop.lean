import JSP1045.PrymLoopCharts
import JSP1045.PrymNodeDiskChart

/-! Local inverses of analytic coordinates supply the path charts. -/
noncomputable section
set_option maxHeartbeats 260000
namespace JSP1045.Prym.Neck
open Filter Topology Function Near
open OAI.NumberTheory.Transcendence Analytic
variable {X : Type} [TopologicalSpace X] [Plots X]
  {p : C(X,ℂ)} {x : X} {e : X → ℂ × ℂ}

theorem invert (p : C(X,ℂ)) (he : HolIsoAt e x) (zero : e x = 0) :
    ∃ c : LoopChart p x, c.inv = e ∧ HolAt c.lift 0 := by
  obtain ⟨g,hg,l,r⟩ := he.exists_symm
  rw [zero] at hg r
  have eg : g 0 = x := by rw [← zero];exact l.self_of_nhds
  exact ⟨⟨g,e,eg,hg.holAt.eventually.mono (fun _ h => h.continuousAt),
    he.holAt.eventually.mono (fun _ h => h.continuousAt),r,l⟩,rfl,hg.holAt⟩

theorem strip (he : HolIsoAt e x) (zero : e x = 0)
    (time : ∀ᶠ z in 𝓝 x, p z = (e z).2) :
    ∃ c : StripChart p x, HolAt c.lift 0 := by
  obtain ⟨c,eq,hol⟩ := invert p he zero
  subst e
  have ht : Tendsto c.lift (𝓝 0) (𝓝 x) := by simpa only [c.center] using hol.continuousAt.tendsto
  refine ⟨⟨c,?_⟩,hol⟩
  filter_upwards [ht.eventually time,c.left] with z h l
  exact h.trans (congrArg Prod.snd l)

theorem bridge {d : C(X,X)} (fixed : d x = x)
    (he : HolIsoAt e x) (zero : e x = 0)
    (time : ∀ᶠ z in 𝓝 x, p z = (e z).1 * (e z).2)
    (deck : ∀ z, e (d z) = (e z).swap) :
    ∃ c : BridgeChart p d x, c.inv = e ∧ HolAt c.lift 0 := by
  obtain ⟨c,eq,hol⟩ := invert p he zero
  subst e
  have ht : Tendsto c.lift (𝓝 0) (𝓝 x) := by simpa only [c.center] using hol.continuousAt.tendsto
  refine ⟨⟨c,?_,?_⟩,rfl,hol⟩
  · filter_upwards [ht.eventually time,c.left] with z h l
    rw [h,l]
  · have hd : Tendsto (d ∘ c.lift) (𝓝 0) (𝓝 x) := by
      have a := (d.continuous.tendsto x).comp ht
      rwa [fixed] at a
    filter_upwards [hd.eventually c.right,c.left] with z h l
    simp only [comp_apply,deck,l] at h
    exact h

end JSP1045.Prym.Neck
#print axioms JSP1045.Prym.Neck.bridge
