import JSP1045.LogVelocity

noncomputable section
namespace JSP1045
open AlgebraicGeometry Set Filter Topology Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
variable {G : AGp (Sp ℂ)} (d : G.SemiData)
variable {X ι : Type} [Var X] [Fintype ι] {z : X → ι → ℂ} {x : X} {j : X → Points d}

theorem local_log (hj : Morph j) (x : X) :
    HolAt (fun y => logZero d (difference d j (y,x))) x ∧
      ∀ᶠ y in 𝓝 x, expG d (logZero d (difference d j (y,x))) = j y - j x := by
  have h : HolAt (fun y => difference d j (y,x)) x :=
    ((difference_morph d hj).comp (Morph.id.prodMk (Morph.const x))).holAt _
  have eq : difference d j (x,x) = 0 := add_neg_cancel _
  refine ⟨(show HolAt (logZero d) (difference d j (x,x)) from
      eq.symm ▸ logZero_hol d).comp (f := fun y => difference d j (y,x)) h,?_⟩
  have e : ∀ᶠ g in 𝓝 (0 : Points d), expG d (logZero d g) = g := by
    have a := localInv_right (exp_iso d 0)
    rw [map_zero] at a
    exact a
  have k : Tendsto (fun y => difference d j (y,x)) (𝓝 x) (𝓝 0) := eq ▸ h.continuousAt.tendsto
  exact (k.eventually e).mono fun y hy => hy.trans (sub_eq_add_neg _ _).symm

theorem velocity_log {f : X → LieG G} {b : Points d}
    (hz : HolIsoAt z x) (hf : HolAt f x) (he : ∀ᶠ y in 𝓝 x, expG d (f y) = j y - b) :
    velocity d j z x = chartDeriv z f x := by
  have ht : Tendsto (fun y => f y - f x) (𝓝 x) (𝓝 0) := by
    simpa only [sub_self] using (hf.continuousAt.tendsto.sub_const (f x))
  have eq : (fun y => logZero d (difference d j (y,x))) =ᶠ[𝓝 x] fun y => f y - f x := by
    filter_upwards [he, ht.eventually (logZero_exp d)] with y hy ht'
    have e : expG d (f y - f x) = difference d j (y,x) := by
      rw [map_sub,hy,he.self_of_nhds,sub_sub_sub_cancel_right]
      exact sub_eq_add_neg _ _
    exact e ▸ ht'
  unfold velocity
  rw [chartDeriv_congr hz eq]
  exact ((hasFDerivAt_chartDeriv hz hf).sub_const (f x)).fderiv

end JSP1045
