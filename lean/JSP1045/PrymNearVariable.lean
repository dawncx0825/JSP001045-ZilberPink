import JSP1045.PrymNearScale
import JSP1045.PrymNearAxis

/-! Relative node charts preserving all free parameters. -/
noncomputable section
namespace JSP1045.Prym.Near
open Filter Topology Function
open OAI.NumberTheory.Transcendence Analytic

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]

structure RelativeChart (a : X → B) (p : X → ℂ) (d : X → X) (x : X) where
  e : OpenPartialHomeomorph X (B × (ℂ × ℂ))
  mem : x ∈ e.source
  zero : (e x).2 = 0
  axis : ∀ z ∈ e.source, (e z).1 = a z
  value : ∀ z ∈ e.source, p z = (e z).2.1 * (e z).2.2
  deck : ∀ z ∈ e.source, d z ∈ e.source ∧ e (d z) = ((e z).1,(e z).2.swap)

private theorem half_unit {a : ℂ} (ha : a ≠ 0) :
    ∃ w : ℂ → ℂ, HolAt w a ∧ ∀ᶠ z in 𝓝 a, w z ^ 2 * z = 1 := by
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq a (show 0 < 2 by decide)
  have nc : c ≠ 0 := fun h => ha (by rw [← hc,h]; simp)
  have hs : HolIsoAt (fun x : ℂ => x ^ 2) c := by
    apply HolIsoAt.of_fderiv_bijective
    · exact holAt_of_analyticAt (analyticAt_id.pow 2)
    · rw [(hasDerivAt_pow 2 c).hasFDerivAt.fderiv]
      have hu : IsUnit ((2 : ℕ) * c ^ (2 - 1)) := by
        simp [nc]
      change Function.Bijective (fun y : ℂ => y * ((2 : ℕ) * c ^ (2 - 1)))
      simpa only [ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,mul_comm]
        using (hu.smul_bijective (β := ℂ))
  obtain ⟨g,hg,_,r⟩ := hs.exists_symm
  change HolIsoAt g (c ^ 2) at hg
  change ∀ᶠ y in 𝓝 (c ^ 2), g y ^ 2 = y at r
  rw [hc] at hg r
  have gn : g a ≠ 0 := fun h => ha (by rw [← r.self_of_nhds,h]; simp)
  refine ⟨fun z => (g z)⁻¹,hg.holAt.inv gn,?_⟩
  filter_upwards [r,eventually_ne_nhds ha] with z hz hn
  rw [inv_pow,hz,inv_mul_cancel₀ hn]

variable [Plots X] [Plots B] {ι : Type} [Fintype ι]
    {x : X} {a : X → B} {e : X → ℂ × ℂ} {p A : X → ℂ} {d : X → X}

theorem relative_chart (f : B → ι → ℂ) (hf : HolIsoAt f (a x))
    (he : HolIsoAt (fun z => (a z,e z)) x) (h0 : e x = 0)
    (hA : HolAt A x) (hn : A x ≠ 0)
    (hd : Continuous d) (hi : Involutive d) (hx : d x = x)
    (h : ∀ z, (e z).1 * (e z).2 = p z * A z ∧
      e (d z) = (e z).swap ∧ A (d z) = A z ∧ a (d z) = a z) :
    Nonempty (RelativeChart a p d x) := by
  obtain ⟨w,hw,hr⟩ := half_unit hn
  have wn : w (A x) ≠ 0 := by
    intro hz
    have := hr.self_of_nhds
    simp [hz] at this
  let k := fun z => w (A z) • e z
  have hk : HolIsoAt (fun z => (a z,k z)) x := scale_iso f hf he h0 (hw.comp hA) wn
  have H : ∀ᶠ z in 𝓝 x, p z = (k z).1 * (k z).2 := by
    filter_upwards [hA.continuousAt.eventually hr] with z hu
    change p z = w (A z) * (e z).1 * (w (A z) * (e z).2)
    calc
      _ = p z * (w (A z)^2 * A z) := by rw [hu,mul_one]
      _ = w (A z)^2 * ((e z).1 * (e z).2) := by rw [(h z).1];ring
      _ = _ := by ring
  obtain ⟨b,hb,eq,sub⟩ := hk.exists_chart_subset (s :=
    {z | p z = (k z).1 * (k z).2}) H
  refine ⟨b.toOpenPartialHomeomorph.restrOpen (d ⁻¹' b.source) (b.open_source.preimage hd),
    ⟨hb,show d x ∈ b.source by rwa [hx]⟩,?_,?_,?_,?_⟩
  · change (b x).2 = 0
    rw [eq]
    simp [k,h0]
  · intro z _
    exact congrArg Prod.fst (congrFun eq z)
  · intro z hz
    change p z = (b z).2.1 * (b z).2.2
    rw [eq]
    exact sub hz.1
  · intro z hz
    change z ∈ b.source ∧ d z ∈ b.source at hz
    refine ⟨⟨hz.2,show d (d z) ∈ b.source by rw [hi z];exact hz.1⟩,?_⟩
    change b (d z) = ((b z).1,(b z).2.swap)
    rw [eq]
    simp [k,(h z).2.1,(h z).2.2.1,(h z).2.2.2]

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.relative_chart
