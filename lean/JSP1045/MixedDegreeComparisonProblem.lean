/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/DegreeEstimates/ComparisonProblem.lean
Changes for JSP1045. Use ordinary imports, the local generic-group
proof and the local uniform detector. Keep the optimization input.
-/


import JSP1045.ArithRankTarget
import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Regular
import JSP1045.ArithSample
import JSP1045.MixedDegreeGap
import JSP1045.MixedDegreeLeaf
import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.TileEstimates

/-!
# The query
-/



noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
open OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Direct

open Period OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open Nonstandard ReturnEstimates
open scoped Matrix.Norms.Elementwise

abbrev beats [M : World] (e : ★TensorExpr) : ★ ℕ := ☆(stock e)
abbrev swept [M : World] (X : InternalSystem) (e : ★TensorExpr) : Prop := ☆(MumfordTate.HasDetector X.X e)

abbrev Query [M : World] := ★OptimizationInput

namespace Query

section
variable [M : World] (q : Query)

abbrev X : InternalSystem := ☆q.staff
local instance : Nonempty TensorExpr := ⟨.x⟩
abbrev e : ★TensorExpr := ☆q.e
abbrev A : Ix := ☆q.a
abbrev N := q.X.track q.e
abbrev B := q.A.sum q.N
abbrev Notes := Jet.Z q.X q.e
abbrev Switch := Jet.ZEnd q.X q.e

abbrev price : ★ ℕ := ☆q.price

variable [Arith M]

abbrev scale (v : q.Notes) : ★ ℝ :=
  max q.price (vnorm v)

/-- Predicates and bookkeeping filled once for the query. -/
structure Profile (b : ★ ℕ) : Prop where
  std : Standard b
  req : ☆(q.Request b)
  ready : ReadyArea q.X
  fin : Finished q.X
  size : StdArity q.A
  sizeN : StdArity q.N
  sizeB : StdArity q.B
  exp : Standard (beats q.e)
  sweep : swept q.X q.e
  cost : Standard ☆q.n

end

lemma profile : ∀ᵂ M, ∀ (q : Query) {b}, Standard b → ☆(q.Request b) →
    Finished q.X → q.Profile b := by
  eventually M =>
  intro q b hb req fin
  have a : ReadyArea q.X := by
    refine ⟨?_,⟨b,hb,?_⟩,b,hb,?_⟩
    · transfer [req]; exact req.good
    · transfer [req]; exact req.size
    · transfer [req]; exact req.safe
  have he : Standard (beats q.e) := hb.of_le (by transfer [req]; exact req.stock)
  have := ‡indexWorld
  have := ‡finite_track a.size a.good he
  have := ‡finite_index a.size
  have sa : StdArity q.A := by
    apply (q.X.index.standard.add hb).of_le
    transfer [req]
    change Fintype.card (_ ⊕ _) ≤ _
    rw [Fintype.card_sum]
    exact Nat.add_le_add_left req.card _
  have := Ix.finite sa
  exact ⟨hb,req,a,fin,sa,q.N.standard,q.B.standard,he,
    by transfer [req]; exact req.sweep,
    hb.of_le (by transfer [req]; exact req.cost)⟩

end Query
end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
