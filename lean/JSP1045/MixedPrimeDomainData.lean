/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Pink/PrimeDomainData.lean
Changes for JSP1045. Redirect imports to the local real-component proof and its dependents.
-/
module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.PureDomainLaws
import OAI.AlgebraicGeometry.ZilberPink.Pink.PurePairing
import OAI.AlgebraicGeometry.ZilberPink.Pink.ArithmeticDensity
import OAI.AlgebraicGeometry.ZilberPink.Pink.FlagHorizontal
import JSP1045.MixedPolarCoordinates
import JSP1045.MixedArithmeticStabilizer

/-!
# PureDomainData of prime seats
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace PointedDomain

theorem Prime.lightsOn {m : PointedDomain} (p : m.Prime) : Nonempty m.PureDomainData := by
  obtain ⟨B,q,i,t⟩ := Lens.pairing p
  have := p.contractible
  exact ⟨{
    B := B
    rat := q
    isom := i
    pure := t
    eqvt := flag_push
    horiz := horizontal m
    inj := p.flag_inj
    nonempty := p.nonempty
    simply := inferInstance
    real := p.real
    seed := p.seed
    dense := p.dense
    compact := moves_compact
    powers := p.powers
    span := p.span_moves
    mono := fun K => p.crest.dense p.minimal (p.seed m.pt).noncompact (m.arithmetic K)
    elliptic := p.elliptic
    stable := toric_stable
    centralizer := p.centralizer }⟩
