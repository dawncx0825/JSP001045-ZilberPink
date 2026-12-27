/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/DegreeEstimates/BoundInputs.lean
Changes for JSP1045. Use ordinary imports, the local generic-group
proof and the local uniform detector. Keep the optimization input.
-/


import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.PeriodTarget
import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.TileData
import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.TileEstimates
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.SafeRadius
import JSP1045.ArithUniformDetection

/-!
# Inputs wired
-/



noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

open Period OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open Nonstandard

lemma preparation : Preparation where
  safe := ReturnEstimates.exists_safe
  sweep := MumfordTate.Direct.sweep_exists
  limited := MumfordTate.Direct.sweep_std

theorem objective_of_finale (h : ReturnEstimates.Bridges → TileBounds) : LocalPeriodBound := by
  intro _ service low grid jet mt R hs build T spec
  apply extracts_of_individual preparation hs _ spec
  let fin : Individual Finished := h low
  unfold Individual at fin ⊢
  unfold Availability.Builds at build
  eventually M =>
  intro v b std req fit
  let X : InternalSystem := ☆(v.staff)
  have good : ☆(X.X.Good) := by transfer +zeta [req]; exact req.good
  have tate : ☆(X.X.HasTate) := by transfer +zeta [req]; exact req.tate
  have small : LimitedSize X := ⟨b,std,by transfer +zeta [req]; exact req.size⟩
  have run : ☆(MumfordTate.WeightCondition X.X) := by transfer +zeta [req]; exact req.tuned.weightCondition
  have := ‡grid
  have := ‡AutWorld.event
  have av := ‡service X good small (‡build X good small fit)
  exact ‡fin v b std req ⟨‡jet X good small av, ‡mt X good tate run small av⟩

end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
