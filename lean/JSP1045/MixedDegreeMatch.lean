/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/DegreeEstimates/Match.lean
Changes for JSP1045. Use ordinary imports, the local generic-group
proof and the local uniform detector. Keep the optimization input.
-/


import JSP1045.MixedDegreeSecondArea
import OAI.AlgebraicGeometry.ZilberPink.Jet.Orbit.Depth

/-!
# Making the matching matrix
-/



noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
open OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Direct

open Period OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open Nonstandard ReturnEstimates
open scoped Matrix.Norms.Elementwise

namespace Query

lemma match_gate (l : Bridges) : ∀ᵂ M, ∀ {q : Query} {b σ τ θ p v u},
    q.PairedData b σ τ θ p v u → ∃ C : q.Switch, Poly u (mnorm C) ∧ ☆(q.TransferData τ p v C) := by
  eventually M =>
  intro q b σ τ θ p v u d
  have loopData := d.loopData
  obtain ⟨π,j,ep,ej⟩ : ∃ (π : Map q.X q.B) (j : Patch q.X),
      ☆(q.ρ = π) ∧ ☆(q.j = j) := by transfer; exact ⟨_,_,rfl,rfl⟩
  obtain ⟨H,hH,k⟩ := ‡(cheap l) q.X d.ready d.fin.mt d.sweep d.exp u d.huge d.sizeB
    (π := π) (j := j) (x := p)
    (by transfer [loopData,ep,ej]; rw [← ep,← ej]; exact loopData.seat) d.low.pay
  obtain ⟨w,C,hg,le,r⟩ : ∃ (w : q.Notes) (C : q.Switch),
      ☆(q.TransferData τ p v C) ∧ vnorm w ≤ H ∧
      ☆(‖C‖ ≤ MumfordTate.allowance (Fintype.card q.d) (‖v‖ + ‖w‖)) := by
    transfer [loopData,ep,ej,k]
    rw [← ep,← ej] at k
    obtain ⟨w,b,le⟩ := k
    obtain ⟨C,g,h⟩ := loopData.gate b.toCuts
    exact ⟨w,C,g,le,h⟩

  have bill := ‡Jet.Orbit.allowance_poly d.huge d.sizeN
    (by transfer; positivity) (d.priceV.add (hH.poly.of_le le) d.huge)
  exact ⟨C,bill.of_le (by transfer [r]; exact r),hg⟩

end Query
end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
