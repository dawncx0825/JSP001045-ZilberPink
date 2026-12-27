/-
SPDX-License-Identifier: Apache-2.0
The analytic identity argument adapts Big.identity from OpenAI/math:
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodRelations/Adelic/Polarization/Countability.lean
Generalized here to holomorphic maps on a complex coordinate ball.
-/
import JSP1045.MarkHodge
import OAI.NumberTheory.Transcendence.GeometricPeriods.HodgeVariation.GenericGroup
import OAI.NumberTheory.Transcendence.Groups.RationalPoint
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Analysis.Analytic.Uniqueness

/-! A single rational surjection on a local holomorphic motion.
The chosen isomorphism need not be unique and no compatibility of
the pointwise maps is required. -/
noncomputable section
namespace JSP1045
open Set Filter Topology Matrix Module
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.GeometricPeriods.Swell

variable {ι : Type} [Fintype ι] {a : ι → ℂ}

private lemma big_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U S : Set (ι → ℂ)} {f : (ι → ℂ) → E}
    (big : ¬ IsMeagre S) (sub : S ⊆ U) (ho : IsOpen U) (hc : IsPreconnected U)
    (hf : AnalyticOnNhd ℂ f U) (hz : ∀ x ∈ S, f x = 0) : ∀ x ∈ U, f x = 0 := by
  obtain ⟨x,hx⟩ : (interior (closure S)).Nonempty := by
    by_contra! no
    exact big (IsNowhereDense.isMeagre no)
  obtain ⟨z,hz',hv⟩ := mem_closure_iff.mp (interior_subset hx) _ isOpen_interior hx
  have eq : EqOn f (fun _ => 0) S := fun _ h => hz _ h
  have on : EqOn f (fun _ => 0) (U ∩ closure S) :=
    eq.of_subset_closure (hf.continuousOn.mono inter_subset_left)
      continuousOn_const (subset_inter sub subset_closure) inter_subset_right
  have e := hf.eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const (v := (0 : E))) hc (sub hv) <| mem_of_superset
      (inter_mem (ho.mem_nhds (sub hv)) (mem_interior_iff_mem_nhds.mp hz'))
      (fun _ h => on h)
  exact fun _ hx => e hx

variable {m n V : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  (P : HomologyPeriods m V) {M : (ι → ℂ) → MHS n} {u : (ι → ℂ) → V}

theorem fixed_projection (hm : FilteredAt M a) (hu : AnalyticAt ℂ u a)
    (pointwise : ∀ᶠ x in 𝓝 a, ∃ A : Matrix (Option m) n ℂ,
      Function.Surjective A.mulVecLin ∧ (M x).IsHom (P.markedMHS (u x)) A) :
    ∃ A : Matrix (Option m) n ℂ, Function.Surjective A.mulVecLin ∧
      ∀ᶠ x in 𝓝 a, (M x).IsHom (P.markedMHS (u x)) A := by
  obtain ⟨hw,g,hg,hf⟩ := hm
  have hga : ∀ᶠ x in 𝓝 a, ∀ i j, AnalyticAt ℂ (fun y => (g y).val i j) x :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => (hg i j).eventually_analyticAt
  obtain ⟨ε,hε,sub⟩ := Metric.mem_nhds_iff.mp
    (pointwise.and (hw.and (hf.and (hu.eventually_analyticAt.and hga))))
  let U := Metric.ball a ε
  have ma : a ∈ U := Metric.mem_ball_self hε
  have op : IsOpen U := Metric.isOpen_ball
  have conn : IsPreconnected U := (convex_ball ..).isPreconnected
  have : Countable (Matrix (Option m) n ℚ) := inferInstanceAs (Countable (Option m → n → ℚ))
  let Z (A : Matrix (Option m) n ℚ) :=
    {x ∈ U | Function.Surjective (A.map (algebraMap ℚ ℂ)).mulVecLin ∧
      (M x).IsHom (P.markedMHS (u x)) (A.map (algebraMap ℚ ℂ))}
  obtain ⟨B,big⟩ : ∃ B, ¬ IsMeagre (Z B) := by
    by_contra! all
    apply not_isMeagre_of_isOpen op ⟨_,ma⟩
    refine (isMeagre_iUnion all).mono (fun x hx => ?_)
    obtain ⟨A,hA,h⟩ := (sub hx).1
    obtain ⟨B,rfl⟩ := isRationalPoint_matrix_iff_range.mp h.rat
    exact mem_iUnion.mpr ⟨B,hx,hA,h⟩
  have nonempty : (Z B).Nonempty := by
    by_contra! no
    exact big (by rw [no, IsMeagre, compl_empty]; exact univ_mem)
  obtain ⟨z,hz,hB,h⟩ := nonempty
  let A := B.map (algebraMap ℚ ℂ)
  have incl : Z B ⊆ U := fun _ hx => hx.1
  refine ⟨A,hB,?_⟩
  filter_upwards [op.mem_nhds ma] with x hx
  refine ⟨h.rat,?_,?_⟩
  · intro w
    rw [(sub hx).2.1, ← (sub hz).2.1]
    exact h.map_W w
  · intro p
    rintro _ ⟨v,hv,rfl⟩
    let r := (g x)⁻¹.val *ᵥ v
    have hr : (g x).val *ᵥ r = v := by
      rw [show r = _ from rfl, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, one_mulVec]
    have fr := ((sub hx).2.2.1 p r).mp (hr.symm ▸ hv)
    let k (y) := A.mulVecLin ((g y).val *ᵥ r)
    have hk : AnalyticOnNhd ℂ k U := by
      intro y hy
      have hg' : AnalyticAt ℂ (fun x => (g x).val *ᵥ r) y :=
        analyticAt_pi_iff.mpr fun i => Finset.analyticAt_fun_sum _ fun j _ =>
          ((sub hy).2.2.2.2 i j).fun_mul analyticAt_const
      exact (A.mulVecLin.toContinuousLinearMap.analyticAt _).comp hg'
    have hs (y) (hy : y ∈ Z B) : k y ∈ (P.markedMHS (u y)).F p :=
      hy.2.2.map_F p ⟨_,((sub hy.1).2.2.1 p r).mpr fr,rfl⟩
    have he : k x = A.mulVecLin v := congrArg A.mulVecLin hr
    rw [← he]
    by_cases hn : p < 0
    · simp [HomologyPeriods.markedMHS, HomologyPeriods.F, twoStepF,hn]
    by_cases hp : p = 0
    · subst p
      let f (y) := markedTheta P.projPeriod HomologyPeriods.pr (u y) (k y)
      have hf' : AnalyticOnNhd ℂ f U := by
        intro y hy
        exact ((P.projPeriod.toContinuousLinearMap.analyticAt _).comp (hk y hy)).sub
          (((HomologyPeriods.pr.toContinuousLinearMap.analyticAt _).comp (hk y hy)).smul
            (sub hy).2.2.2.1)
      rw [P.markedMHS_F_zero, LinearMap.mem_ker]
      exact big_zero big incl op conn hf' (fun y hy => by
        have h := hs y hy
        rw [P.markedMHS_F_zero, LinearMap.mem_ker] at h
        exact h) x hx
    · have h0 : ∀ y ∈ Z B, k y = 0 := fun y hy => by
        simpa [HomologyPeriods.markedMHS, HomologyPeriods.F,twoStepF,hn,hp] using hs y hy
      rw [big_zero big incl op conn hk h0 x hx]
      exact zero_mem _

end JSP1045
#print axioms JSP1045.fixed_projection

