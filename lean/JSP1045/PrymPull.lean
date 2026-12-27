/-
SPDX-License-Identifier: Apache-2.0
The transport argument uses the pullback calculation of OpenAI/math
(OpenAI and contributors), Pink/PurityPair.lean.
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Pink/PurityPair.lean
Changes for JSP1045. Transport WeightCondition directly, without Clear,
and simultaneously pull back the entire subquotient diagram.
-/
module

public import JSP1045.PrymExtract
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Pullback
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.HorizontalFlags

@[expose] public section
noncomputable section
namespace JSP1045.Prym

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration FlagRealization
open Period DegreeEstimates Jacobi.PeriodGeneration Coefficients
variable {H J : Hall} {m n i : FI} {Y : Panel 2 H m} {V : Panel 2 H n}

theorem Prepared.pull (v : Prepared V) (g : Pass J H) : Prepared (V.pull g) := by
  obtain ⟨w,W⟩ := v.weight
  obtain ⟨d,F⟩ := v.grade
  exact ⟨v.sound.pull g, Moderate.pull v.moderate g, fun _ _ _ => v.four _ _ _,
    ⟨w,fun _ => W _⟩,⟨d,fun _ => F _⟩⟩

theorem Extract.pull (a : Extract Y V) (g : Pass J H) : Extract (Y.pull g) (V.pull g) := by
  obtain ⟨n,Q,middle,e,f,h,inj,sur⟩ := a.cut
  obtain ⟨t,u,m⟩ := a.tate
  refine ⟨a.target.pull g,⟨n,Q.pull g,middle.pull g,e,?_⟩,⟨t,?_⟩⟩
  · rw [← pull_pan]
    exact ⟨f.pull g,h.pull g,inj,sur⟩
  · rw [Panel.tate,← Panel.pull_powers g,← pull_pan]
    exact ⟨u.pull g,m⟩

theorem weight_pull {A : Panel 2 H n} {b : Box i A} (w : MumfordTate.WeightCondition b.X)
    (g : Pass J H) {k : FI} (c : Box k (A.pull g)) : MumfordTate.WeightCondition c.X := by
  intro s E fin h e v inv
  have h' (a) : H.loc (g.lift s) a ∈ E := by rw [g.loc_lift]; exact h _
  rw [pan_fiber]
  have base := w (g.lift s) E fin h' e v
  rw [pan_fiber] at base
  apply base
  intro σ
  have hh := inv σ
  change (e.eval ((A.toArithmeticSystem.pull g).tr _ _ _)).val.mulVec _ = _ at hh
  erw [ArithmeticSystem.pull_tr,Pass.sendLift,g.send_via] at hh
  exact hh

theorem Weight.at_pull (weight : Weight V) (g : Pass J H) (c : Box i (V.pull g)) :
    MumfordTate.WeightCondition c.X.plusTate := by
  obtain ⟨k,b,w⟩ := weight
  let T := V.sum (.tate _ _ 1)
  let B : Box (n := FI.of (n ⊕ Unit)) k T :=
    ⟨b.coord,b.X.plusTate.weight,b.X.plusTate.grade,b.X.plusTate.ω,b.c,b.X.plusTate.bud⟩
  have t : T.pull g = (V.pull g).sum (.tate _ _ 1) := by
    rw [show T = V.sum (.tate _ _ 1) from rfl,Panel.pull_sum,Panel.tate,Panel.pull_powers]
  have p : ∀ (C : Box (n := FI.of (n ⊕ Unit)) i (T.pull g)), MumfordTate.WeightCondition C.X :=
    fun C => weight_pull (n := FI.of (n ⊕ Unit)) (A := T) (b := B) w g C
  rw [t] at p
  exact p ⟨c.coord,c.X.plusTate.weight,c.X.plusTate.grade,c.X.plusTate.ω,c.c,c.X.plusTate.bud⟩

end JSP1045.Prym
#print axioms JSP1045.Prym.Extract.pull
#print axioms JSP1045.Prym.Weight.at_pull
