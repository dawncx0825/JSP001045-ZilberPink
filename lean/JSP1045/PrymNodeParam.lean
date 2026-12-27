import JSP1045.PrymNearVariable

/-! Holomorphic coordinates over the full parameter space with an explicit
invariant normalizing factor. -/
noncomputable section
set_option maxHeartbeats 310000
namespace JSP1045.Prym.Neck
open Filter Topology Function Near
open OAI.NumberTheory.Transcendence Analytic
variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]

private theorem relative_unit {a : ℂ} (ha : a ≠ 0) :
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


theorem scaled_family (f : B → ι → ℂ) (hf : HolIsoAt f (a x))
    (he : HolIsoAt (fun z => (a z,e z)) x) (h0 : e x = 0)
    (hA : HolAt A x) (hn : A x ≠ 0)
    (h : ∀ z, (e z).1 * (e z).2 = p z * A z ∧
      e (d z) = (e z).swap ∧ A (d z) = A z) :
    ∃ w : X → ℂ, HolAt w x ∧ w x ≠ 0 ∧
      HolIsoAt (fun z => (a z,w z • e z)) x ∧
      (∀ᶠ z in 𝓝 x, p z = (w z • e z).1 * (w z • e z).2) ∧
      ∀ z, w (d z) = w z ∧ w (d z) • e (d z) = (w z • e z).swap := by
  obtain ⟨w,hw,hr⟩ := relative_unit hn
  have wn : w (A x) ≠ 0 := by
    intro hz
    have := hr.self_of_nhds
    simp [hz] at this
  refine ⟨w ∘ A,hw.comp hA,wn,scale_iso f hf he h0 (hw.comp hA) wn,?_,?_⟩
  · filter_upwards [hA.continuousAt.eventually hr] with z hu
    change p z = w (A z) * (e z).1 * (w (A z) * (e z).2)
    calc
      _ = p z * (w (A z)^2 * A z) := by rw [hu,mul_one]
      _ = w (A z)^2 * ((e z).1 * (e z).2) := by rw [(h z).1];ring
      _ = _ := by ring
  · intro z
    simp [comp_apply,(h z).2.1,(h z).2.2]

end JSP1045.Prym.Neck
#print axioms JSP1045.Prym.Neck.scaled_family
