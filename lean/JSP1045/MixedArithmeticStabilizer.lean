/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Pink/ArithmeticStabilizer.lean
Changes for JSP1045. Redirect imports to the local real-component proof and its dependents.
-/
module

import OAI.AlgebraicGeometry.ZilberPink.Pink.EllipticNeighborhood
public import JSP1045.MixedRealComponents
public import OAI.AlgebraicGeometry.ZilberPink.Pink.ComponentAction
public import OAI.AlgebraicGeometry.ZilberPink.Pink.IntegralNeat
import OAI.NumberTheory.Transcendence.Groups.Arith.Levels

/-!
# PointedDomain Gamma is arithmetic
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace PointedDomain

lemma virtually_moves (m : PointedDomain) : VLe (m.P.pts ℚ) m.moves :=
  (m.P.few.trans_le' m.P.rat_real).trans_le ((warm_mono le_sup_left).trans m.warm_moves)

theorem arithmetic (m : PointedDomain) (K : m.Level) : Arithmetic (m.Gamma K) := by
  have c := (DefinedOver.IsLevel.arithmetic K.property 1).commensurable
  refine ⟨m.Gamma_rat K, ?_⟩
  rw [Gamma_levelAt]
  exact VLe.commensurable (c.vle.trans_le' inf_le_right)
    ((m.virtually_moves.trans_le' (subpoints_int_le _)).inf c.vle')

lemma commensurable (m : PointedDomain) (K L : m.Level) : (m.Gamma K).Commensurable (m.Gamma L) :=
  (m.arithmetic K).commensurable.trans (m.arithmetic L).commensurable.symm

lemma Gamma_countable (m : PointedDomain) (K : m.Level) : (SetLike.coe (m.Gamma K)).Countable :=
  have : Countable (Matrix m.P.n m.P.n ℚ) := inferInstanceAs (Countable (_ → _ → ℚ))
  have : Countable (GL m.P.n ℚ) := Units.val_injective.countable
  ((countable_range (GeneralLinearGroup.map (algebraMap ℚ ℂ) : GL m.P.n ℚ → _)).preimage
    Subtype.val_injective).mono (fun _ h => m.Gamma_rat K h)
