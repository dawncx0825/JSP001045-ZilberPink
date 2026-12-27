/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Jacobi/GrowthData/CircleGrowth.lean
Changes for JSP1045. Bound a prescribed lift via localization at
the time variable on an arbitrary induction chart.
-/
import JSP1045.PrymUniformAxis
import JSP1045.PrymTailChart
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.ModerateGrowth

noncomputable section
set_option maxHeartbeats 260000
namespace JSP1045.Prym.Disk
open Coordinates
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Analytic Geo
open OAI.AlgebraicGeometry.ZilberPink Jacobi Transport GrowthData AG PurePeriod Coefficients
open Lattice.Chart Filter _root_.Topology Set
variable {S : Hall} {b : CurveInduction S} [Fintype b.ι]
    {X : Type} [SACoord X] {g : Growth X} {x : X → b.Y.Pt} {w : X → ℂ}

lemma mild_axis (m : Mild b.Y.H g.base x) (a : SA univ w)
    (h : ∀ i, domain b (x i) (w i)) :
    Mild b.Y.H g.base (fun i => axis b (x i) (w i)) := by
  refine ⟨(axis_sa b).comp (m.sa.prod_mk a),?_⟩
  refine ((Soft.const (1:ℝ)).add m.press).of_le (.of_forall fun i => ?_)
  obtain ⟨-,r,l,d,-⟩ := h i
  rw [dist_eq_norm] at d
  have e := (norm_le_norm_add_norm_sub' (bar b.Y.H (axis b (x i) (w i))) (bar b.Y.H (x i)))
  simp only [Function.comp_apply,pressure]
  unfold axis at *
  linarith

lemma marked_mild {J : Hall} {p : X → J.Mark} (m : SemialgebraicMark p) (e : g.marks p) :
    Mild J g.base (J.loc ∘ p) :=
  mild (air_iff.mpr m) (fun y => (e y).soft)

lemma lift_mild (m : Mild b.Y.H g.base x) (a : SA univ w)
    (h : ∀ i, domain b (x i) (w i)) (t : ∀ i, x i b.t = 0)
    (ne : ∀ i, w i ≠ 0) (inv : Soft ⊤ g.base (fun i => (w i)⁻¹))
    {p : X → (H b).Mark} (e : ∀ i, wet b (p i) = axis b (x i) (w i)) :
    SemialgebraicMark p ∧ g.marks p := by
  have s := mild_axis m a h
  let := b.star.loc.ψ.toAlgebra
  have := b.star.inlet.away
  have both (u : (H b).A) :
      SA univ (fun i => (H b).eval (p i) u) ∧ Soft ⊤ g.base (fun i => (H b).eval (p i) u) := by
    obtain ⟨n,v,k⟩ := IsLocalization.Away.surj b.t u
    have eq : (fun i => (H b).eval (p i) u) =
        fun i => axis b (x i) (w i) v * ((w i)⁻¹)^n := by
      funext i
      rw [inv_pow,← div_eq_mul_inv,eq_div_iff (pow_ne_zero _ (ne i))]
      have q : wet b (p i) b.t = w i := (congrArg (fun y => y b.t) (e i)).trans
        (axis_time b (h i) (t i))
      rw [← e i,← q]
      have l := congrArg ((H b).eval (p i)) k
      rw [map_mul,map_pow] at l
      exact l
    rw [eq]
    exact ⟨(air_iff.mp s.sa v).mul (a.inv.pow _),(s.val v).mul (inv.pow _)⟩
  exact ⟨fun u => (both u).1,fun u => Growth.bound_iff_soft.mpr (both u).2⟩

end JSP1045.Prym.Disk
#print axioms JSP1045.Prym.Disk.lift_mild
