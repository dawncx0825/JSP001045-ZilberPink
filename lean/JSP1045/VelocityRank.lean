import JSP1045.VelocityLocal

/-! The tangent rank of a logarithmic lift on which a linear projection is constant. -/
noncomputable section
namespace JSP1045

open AlgebraicGeometry Set Filter Topology Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG

variable {G : AGp (Sp ℂ)} (d : G.SemiData)
variable {X ι : Type} [Var X] [Fintype ι] {z : X → ι → ℂ} {j : X → Points d}
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedSpace ℝ E] [Plots E] [IsHolModel E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  {t : E} {p : E → X} {u : E → LieG G}

/-- Differentiate a logarithmic lift after translating it to the origin. -/
theorem fderiv_eq_velocity_comp (hj : Morph j) (hp : HolAt p t) (hz : HolIsoAt z (p t))
    (hu : AnalyticAt ℂ u t) (eq : ∀ᶠ y in 𝓝 t, expG d (u y) = j (p y)) :
    fderiv ℂ u t = (velocity d j z (p t)).comp (fderiv ℂ (z ∘ p) t) := by
  let f (x : X) := logZero d (difference d j (x,p t))
  have hf : HolAt f (p t) := (local_log d hj (p t)).1
  have hd : HasFDerivAt (f ∘ localInv z (p t)) (velocity d j z (p t)) ((z ∘ p) t) :=
    hasFDerivAt_chartDeriv hz hf
  have ha : AnalyticAt ℂ (z ∘ p) t := holAt_iff.mp (hz.holAt.comp hp)
  have ht : Tendsto (fun y => u y - u t) (𝓝 t) (𝓝 0) := by
    simpa only [sub_self] using hu.continuousAt.tendsto.sub_const (u t)
  have he : (fun y => u y - u t) =ᶠ[𝓝 t] (f ∘ localInv z (p t)) ∘ (z ∘ p) := by
    filter_upwards [eq, ht.eventually (logZero_exp d),
      hp.continuousAt.tendsto.eventually (localInv_left hz)] with y hy ey iy
    have e : expG d (u y - u t) = difference d j (p y,p t) := by
      rw [map_sub,hy,eq.self_of_nhds]
      exact sub_eq_add_neg _ _
    change u y - u t = f (localInv z (p t) (z (p y)))
    rw [show localInv z (p t) (z (p y)) = p y from iy]
    exact ey.symm.trans (congrArg (logZero d) e)
  exact (hu.differentiableAt.hasFDerivAt.sub_const (u t)).unique
    ((hd.comp t ha.differentiableAt.hasFDerivAt).congr_of_eventuallyEq he)

/-- All lifted tangent vectors come from the kernel of the projected velocity.
This does not require the parametrization to be immersive. -/
theorem velocity_rank (P : LieG G →ₗ[ℂ] F) (hj : Morph j) (hp : HolAt p t)
    (hz : HolIsoAt z (p t)) (hu : AnalyticAt ℂ u t)
    (eq : ∀ᶠ y in 𝓝 t, expG d (u y) = j (p y))
    (flat : ∀ᶠ y in 𝓝 t, P (u y) = P (u t)) :
    finrank ℂ (fderiv ℂ u t).range +
      finrank ℂ (P.comp (velocity d j z (p t)).toLinearMap).range ≤ Fintype.card ι := by
  let V := (velocity d j z (p t)).toLinearMap
  let B := P.comp V
  have e := fderiv_eq_velocity_comp d hj hp hz hu eq
  have zero : P.toContinuousLinearMap.comp (fderiv ℂ u t) = 0 :=
    (P.toContinuousLinearMap.hasFDerivAt.comp t hu.differentiableAt.hasFDerivAt).unique
      ((hasFDerivAt_const (P (u t)) t).congr_of_eventuallyEq flat)
  have incl : (fderiv ℂ u t).range ≤ B.ker.map V := by
    rintro _ ⟨w,rfl⟩
    refine ⟨fderiv ℂ (z ∘ p) t w, ?_, by rw [e]; rfl⟩
    rw [e] at zero
    exact DFunLike.congr_fun zero w
  have bound := (Submodule.finrank_mono incl).trans (Submodule.finrank_map_le V B.ker)
  change _ + finrank ℂ B.range ≤ _
  rw [add_comm]
  exact (Nat.add_le_add_left bound _).trans_eq
    (B.finrank_range_add_finrank_ker.trans (finrank_pi ℂ))

end JSP1045
