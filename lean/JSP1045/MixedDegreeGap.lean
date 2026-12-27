/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/DegreeEstimates/Gap.lean
Changes for JSP1045. Use ordinary imports, the local generic-group
proof and the local uniform detector. Keep the optimization input.
-/


import JSP1045.ArithGraphHeight
import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.FixesTensor

/-!
# The gap test
-/



noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
open OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Direct

open Period OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open Nonstandard ReturnEstimates
open scoped Matrix.Norms.Elementwise

open MumfordTate

section
variable (X : SystemData) (e : TensorExpr)

abbrev reading (s : X.X.H.Mark) := (pan X.X.V e).fiber s

abbrev GapAt (s : X.X.H.Mark) (n m : ℕ) :=
  ∀ w : e.idx X.X.n → ℤ, ‖w‖ ≤ n →
    column w ∈ (reading X e s).W 0 →
    (∃ y ∈ (reading X e s).F 0, dist (column w) y < 1 / (m+1 : ℝ)) →
    column w ∈ (reading X e s).F 0
end

lemma gap : ∀ᵂ M, ∀ {X : InternalSystem}, ☆(X.X.Good) → HodgeEstimates X →
    ∀ {e : ★TensorExpr}, Standard ☆(stock e) →
      ∀ {n : ★ ℕ}, Standard n → ∀ {m : ★ ℕ}, Huge (m : ★ ℝ) →
      ∀ {i} {π : Map X i} {j : Patch X} {x : Space i}, Pays .small x → ☆(x ∘ π ∈ X.X.U j) →
        ☆(GapAt X e (X.X.lift j (x ∘ π)) n m) := by
  eventually M =>
  intro X g rich e he n hn m hm i π j x pay mem
  obtain ⟨s,eq,k,ps⟩ := ‡to_mark g pay mem

  have t (w : ShearRoutes X e) (y : ★(e.idx X.X.n → ℂ))
      (hw : ☆(‖w‖ ≤ n)) (wt : ☆(column w ∈ (reading X e s).W 0))
      (ft : ☆(y ∈ (reading X e s).F 0))
      (le : ☆(dist (column w) y < 1 / (m+1 : ℝ))) :
      ☆(FixesTensor (X.X.V.fiber s).mt e w) := by
    refine rich.gap he k ps (y := y) (hn.limited.of_le ?_ ?_) ?_ ?_
      ((Limited.one.div_huge (hm.add_limited Limited.one)).of_le ?_ ?_)
    · transfer; exact norm_nonneg _
    · transfer [hw]; exact hw
    · transfer [wt]; exact wt
    · transfer [ft]; exact ft
    · transfer; exact dist_nonneg
    · transfer [le]; exact le.le
  transfer [eq,t]
  rw [←eq]
  rintro w hw wt ⟨y,ft,le⟩
  exact (keeps_iff_pan.mp (t _ _ hw wt ft le)).2

end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
