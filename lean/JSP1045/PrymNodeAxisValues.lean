import JSP1045.PrymNodeAnchoredAxis
import JSP1045.PrymNodeMoving
import JSP1045.PrymNearAxis

/-! A homotopy only needs to be holomorphic on its last axis.
This gives all analytic coefficients in the de Rham pencil. -/
noncomputable section
set_option maxHeartbeats 190000
namespace JSP1045.Prym.FreeBase
open AlgebraicGeometry Filter _root_.Topology Function
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Analytic
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open scoped unitInterval
variable {H : Hall} {ι : Type} [Finite ι] {C : FreeBase (hallChart H) ι}
    {q : ℂ × I → (Sp C.Y.A).pt ℂ} {x : (Sp C.Y.A).pt ℂ}
    {R : Type} [CommRing R] {β : ℂ → (Sp R).pt ℂ} (i : C.Y.A →+* R)

theorem last_coefficients (motion : Near.Vary.Motion (Near.time C) q x)
    (val : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ l, (β t).toRingHom (i l) = (q (t,1)).toRingHom l) :
    ∃ c : ι → ℂ → ℂ, (∀ j, AnalyticAt ℂ (c j) 0) ∧
      ∀ᶠ t in 𝓝[≠] (0:ℂ), (β t).toRingHom (i C.t) = t ∧
        ∀ j, (β t).toRingHom (i (C.k j)) = c j t := by
  have lim : Tendsto (fun t : ℂ => (t,(1:I))) (𝓝[≠] 0) (𝓝 (0,1)) :=
    (tendsto_id.prodMk_nhds tendsto_const_nhds).mono_left nhdsWithin_le_nhds
  refine ⟨fun j t => (q (t,1)).toRingHom (C.k j),
    fun j => Graph.Generic.directions_analytic motion.hol (C.k j),?_⟩
  filter_upwards [val,lim.eventually (motion.time 1)] with t hv ht
  refine ⟨?_,fun j => hv _⟩
  rw [hv,← Sp.eval_raw]
  exact ht

end JSP1045.Prym.FreeBase
#print axioms JSP1045.Prym.FreeBase.last_coefficients
