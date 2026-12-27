/-
SPDX-License-Identifier: Apache-2.0
Openness lemma adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Pink/PositiveForms.lean
Changes for JSP1045. Retain only spectral openness. For the continuation
argument, propagate Hermitian symmetry analytically and use the closed
positive semidefinite cone together with invertibility.
-/
import JSP1045.PrymPolarDisk
import OAI.NumberTheory.Transcendence.Exponential.Siegel.MatrixAnalytic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order

noncomputable section
namespace JSP1045.Prym.Polar
open OAI.NumberTheory.Transcendence MatrixAnalytic
open Matrix Set Filter
open scoped _root_.Topology ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.Operator in
private lemma positive_near {A : Matrix n n ℂ} (h : A.PosDef) :
    ∀ᶠ B in 𝓝 A, B.IsHermitian → B.PosDef := by
  have s : spectrum ℝ A ⊆ Ioi 0 := by
    rw [h.isHermitian.spectrum_real_eq_range_eigenvalues]
    exact range_subset_iff.mpr h.eigenvalues_pos
  have w : ∀ᶠ B in 𝓝 A, spectrum ℝ B ⊆ Ioi 0 :=
    ((upperHemicontinuous_spectrum ℝ (Matrix n n ℂ)).upperHemicontinuousAt A _
      (isOpen_Ioi.mem_nhdsSet.mpr s)).mono fun _ => isOpen_Ioi.mem_nhdsSet.mp
  filter_upwards [w] with B hB hb
  rw [hb.spectrum_real_eq_range_eigenvalues] at hB
  exact hb.posDef_iff_eigenvalues_pos.mpr (range_subset_iff.mp hB)

open scoped Matrix.Norms.Elementwise

/-- On a connected open domain, real analytic invertible matrices are
positive definite everywhere if they are positive definite on a nonmeagre
subset. The Hermitian condition itself is a conclusion of continuation. -/
theorem positive_extend {U V : Set ℂ} {B : ℂ → Matrix n n ℂ}
    (ho : IsOpen U) (hc : IsPreconnected U) (an : AnalyticOnNhd ℝ B U)
    (unit : ∀ z ∈ U, IsUnit (B z)) (big : ¬ IsMeagre V) (sub : V ⊆ U)
    (pos : ∀ z ∈ V, (B z).PosDef) : ∀ z ∈ U, (B z).PosDef := by
  have herm (z : ℂ) (hz : z ∈ U) : (B z).IsHermitian := by
    apply Matrix.ext
    intro i j
    have eq : Set.EqOn (fun t => star (B t j i)) (fun t => B t i j) V :=
      fun t ht => congrArg (fun A : Matrix n n ℂ => A i j) (pos t ht).isHermitian.eq
    exact identity big sub ho hc
      (fun t ht => (Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp
        ((an t ht).matrix_apply j i))
      (fun t ht => (an t ht).matrix_apply i j) eq hz
  let D := U ∩ {z | (B z).PosDef}
  obtain ⟨z,hz⟩ := nonempty_of_not_isMeagre big
  suffices U ⊆ D from fun _ h => (this h).2
  refine hc.subset_of_closure_inter_subset (u := D) ?_ ⟨z,sub hz,sub hz,pos z hz⟩ ?_
  · rw [isOpen_iff_mem_nhds]
    rintro t ⟨ht,hp⟩
    filter_upwards [ho.mem_nhds ht, (an t ht).continuousAt.eventually (positive_near hp)]
      with s hs h
    exact ⟨hs,h (herm s hs)⟩
  · rintro t ⟨cl,ht⟩
    have ps : (B t).PosSemidef := by
      by_contra neg
      have hclosed : IsClosed {A : Matrix n n ℂ | A.PosSemidef} :=
        Matrix.posSemidef_is_closed
      obtain ⟨s,hs,h⟩ := mem_closure_iff_nhds.mp cl _
        ((an t ht).continuousAt (hclosed.isOpen_compl.mem_nhds neg))
      exact hs (Matrix.PosDef.posSemidef h.2)
    exact ⟨ht,ps.posDef_iff_isUnit.mpr (unit t ht)⟩

end JSP1045.Prym.Polar
#print axioms JSP1045.Prym.Polar.positive_extend
