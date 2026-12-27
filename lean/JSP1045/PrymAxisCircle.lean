/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Jacobi/GrowthData/Circle.lean
Changes for JSP1045. Estimate both directions over an arbitrary marked base.
-/
import JSP1045.PrymAxisBound
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.UntwistVariation
noncomputable section
set_option maxHeartbeats 370000
namespace JSP1045.Prym.Disk
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Analytic Geo
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients GrowthData PurePeriod AG HodgeMetric
open Lattice.Chart Filter _root_.Topology Set
open scoped Matrix.Norms.Operator
variable {S J : Hall} {b : CurveInduction S} [Fintype b.ι]
    {o : Hom J b.Y.H} {k : ℕ} {A : Axes b o (radius b o k)}
    {n : Type} [DecidableEq n] [Fintype n] {V : Coeff (H b) n}
    {X : Type} {g : Growth X} {x : X → J.Mark} {w : X → ℂ}
open MatrixAnalytic
variable (E : Extension A V) (good : V.Good)

include good in
lemma Extension.circle [SACoord X] [TopologicalSpace X] [SASpace univ X]
    (cx : Continuous x) (m : Mild b.Y.H g.base (fun i => o.pt (J.loc (x i)))) :
    ∃ N : ℕ, ∀ i q, ‖q‖ = rim b o k (x i) →
      ‖(E.F (x i) q).val‖ ≤ Soft.cap (g.base i)^N ∧
      ‖(E.F (x i) q)⁻¹.val‖ ≤ Soft.cap (g.base i)^N := by
  let U (s : Bool) := {t : X × ℂ | ‖t.2‖ = rim b o k (x t.1) ∧
    phase s * t.2 ∈ Complex.slitPlane}
  let OK (N : ℕ) (t : X × ℂ) :=
    ‖(E.F (x t.1) t.2).val‖ ≤ Soft.cap (g.base t.1)^N ∧
    ‖(E.F (x t.1) t.2)⁻¹.val‖ ≤ Soft.cap (g.base t.1)^N
  have arc (s : Bool) : ∀ᶠ N in atTop, ∀ t ∈ U s, OK N t := by
    have us : SA univ (fun t => t ∈ U s) := by
      have h : SA univ (fun i => pressure b.Y.H (o.pt (J.loc (x i)))) :=
        (pressure_sa _).comp m.sa
      simp only [U,mem_ofPred_eq,rim,radius,Complex.mem_slitPlane_iff]
      sadef
    have := SASpace.subtype us
    let f (t : U s) := t.val.1
    have c : Continuous f := continuous_subtype_val.fst
    let G : Growth (U s) := ⟨g.base ∘ f,fun t => g.two _⟩
    obtain ⟨a,d⟩ := E.edges good (g := G) (x := x ∘ f) (cx.comp c)
      (m.pull SA.self.val.fst) (w := fun t => t.val.2) (fun t => t.prop.1)
      SA.self.val.snd continuous_subtype_val.snd s (fun t => t.prop.2)
    filter_upwards [(Growth.mat_iff_bound.mp a).soft.eventually_pow,
      (Growth.mat_iff_bound.mp d).soft.eventually_pow] with N h₁ h₂ t m
    exact ⟨eventually_top.mp h₁ ⟨t,m⟩, eventually_top.mp h₂ ⟨t,m⟩⟩
  obtain ⟨N,a,d⟩ := ((arc false).and (arc true)).exists
  refine ⟨N,fun y q e => ?_⟩
  have ne : q ≠ 0 := norm_pos_iff.mp (e.symm ▸ A.rim_pos _)
  rcases Complex.mem_slitPlane_or_neg_mem_slitPlane ne with g|g
  · exact a (y,q) ⟨e,by simpa [phase] using g⟩
  · exact d (y,q) ⟨e,by simpa [phase] using g⟩

open scoped Matrix.Norms.Elementwise in
private lemma diff_inv (s : J.Mark) (w : ℂ) (hw : ‖w‖ < radius b o k s / 2) :
    DifferentiableAt ℂ (fun q => (E.F s q)⁻¹.val) w := by
  simpa only [← Matrix.coe_units_inv] using!
    ((E.hol s w hw).matrix_inv (E.F s w).isUnit).differentiableAt

include good in
theorem Extension.moderate : Moderate (fun s => E.F s 0) := by
  intro Y _ _ _ y c a g h
  obtain ⟨N,l⟩ := E.circle good c ((marked_mild a h).transport o)
  have hol i w (hw : ‖w‖ ≤ rim b o k (y i)) :
      AnalyticAt ℂ (fun q => (E.F (y i) q).val) w :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      (E.diff _ _ (hw.trans_lt (A.rim_lt _)))
  constructor
  · refine Growth.mat_iff_bound.mpr (Growth.bound_iff_soft.mpr ⟨N,.of_forall fun i => ?_⟩)
    exact circle_bound (f := fun q => (E.F (y i) q).val)
      (fun w hw => (hol i w hw).differentiableAt) (fun _ e => (l i _ e).1)
      (by rw [norm_zero];exact (A.rim_pos _).le)
  · refine Growth.mat_iff_bound.mpr (Growth.bound_iff_soft.mpr ⟨N,.of_forall fun i => ?_⟩)
    refine circle_bound (f := fun q => (E.F (y i) q)⁻¹.val)
      (fun w hw => ?_) (fun _ e => (l i _ e).2) (by rw [norm_zero];exact (A.rim_pos _).le)
    exact diff_inv E _ _ (hw.trans_lt (A.rim_lt _))

end JSP1045.Prym.Disk
#print axioms JSP1045.Prym.Disk.Extension.moderate
