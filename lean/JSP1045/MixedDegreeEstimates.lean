/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/DegreeEstimates/Estimates.lean
Changes for JSP1045. Use ordinary imports, the local generic-group
proof and the local uniform detector. Keep the optimization input.
-/


import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.PeriodTarget
import JSP1045.MixedDegreeConclusion
import JSP1045.MixedDegreeBoundInputs

/-!
# Endpoint assembly
-/

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

theorem periodEstimates : LocalPeriodBound :=
  objective_of_finale finale

end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
