/-
SPDX-License-Identifier: Apache-2.0
Adapted from the fixed height and depth arguments of OpenAI/math
(OpenAI and contributors).
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/FlagGeneration/GeometricDetection/Realization.lean
Changes for JSP1045. Read both arbitrary monomorphisms and epimorphisms
between companion systems on one marked chart.
-/
module
public import JSP1045.PrymRead
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.ProgramDepth

@[expose] public section
noncomputable section
namespace JSP1045.Prym.Companion
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration FlagRealization GeometricDetection
open Period Availability Nonstandard Transport Function

variable {X : SystemData} {Y Z : Companion X}

section
variable [M : World] [Arith M]
abbrev rank (Y : Companion X) := InternalSystem.rank ☆(Y.data)
end

private theorem standard_imp (p : Prop) : ∀ᵂ M, p → ☆(p) := by
  by_cases h : p
  · eventually M =>
    intro _
    transfer
    exact h
  · eventually M =>
    intro hp
    exact (h hp).elim

theorem arrow (hx : X.X.Good) (f : Y.V.Map Z.V) :
    ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {S : Scale}
      [Finite Y.rank.E] [Finite Z.rank.E] {g : JumpContext S ☆X} {t : Test S ☆X}
      (u : Reading g t (Y.family g)) (v : Reading g t (Z.family g)),
      u.U = Y.panel → v.U = Z.panel → TangentStage S ☆X g.x g.j t →
      (f.Mono → Arrow u v (Inj (i := Y.rank) (j := Z.rank))) ∧
      (f.Epi → Arrow u v (Surj (i := Y.rank) (j := Z.rank))) := by
  obtain ⟨a,ha⟩ := GrowthBounds.HeightBound.exists_height f.β
  obtain ⟨d,hd⟩ := finite_program_depth X.X hx (Function.uncurry f.dR)
  eventually M =>
  intro _ _ S _ _ g t u v eu ev c
  let b : iMat ℚ Z.rank.E Y.rank.E := ✧f.β
  let R : internalMatrix ☆X Z.rank.E Y.rank.E := ✧f.dR
  have mp : ☆((⬡(u.U)).LogPanelMap ⬡(v.U) b R) := by
    rw [eu,ev]
    transfer +zeta +merge
    exact ⟨⟨f,rfl,rfl⟩,by exact (Matrix.mul_zero _).trans (Matrix.zero_mul _).symm⟩
  have p : Plains Z.rank.E Y.rank.E b := by
    intro i j
    apply ‡GrowthBounds.HeightBound.standard_rat (‡(standard_fixed a))
    transfer +zeta +merge
    exact ha i j
  have r : AcceptedMatrix (I := Y.rank.E) (J := Z.rank.E) g t R := by
    intro i j
    apply ‡accepted c (‡(standard_fixed d))
    transfer +zeta +merge
    exact hd (i,j)
  constructor
  · intro inj
    refine ⟨b,R,by transfer [mp]; exact mp,?_,p,r⟩
    have hi := ‡(standard_imp f.Mono) inj
    unfold Inj
    transfer +zeta +merge [hi]
    exact hi
  · intro surj
    refine ⟨b,R,by transfer [mp]; exact mp,?_,p,r⟩
    have hs := ‡(standard_imp f.Epi) surj
    unfold Surj
    transfer +zeta +merge [hs]
    exact hs

end JSP1045.Prym.Companion
#print axioms JSP1045.Prym.Companion.arrow
