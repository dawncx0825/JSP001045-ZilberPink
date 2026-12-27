/-
SPDX-License-Identifier: Apache-2.0
Uses the marking and plot arguments of OpenAI/math, FlagRealization/
Endomorphisms.lean and GeometricDetection/Realization.lean.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/FlagGeneration
Changes for JSP1045. Vary the Hodge panel while retaining the same chart
and chosen marking sectors, to read an arbitrary fixed subquotient.
-/
module
public import JSP1045.PrymSubquotient
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.Generation
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.Endomorphisms
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.AdmissiblePlots
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.Realization
import all OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.Realization
import OAI.AlgebraicGeometry.ZilberPink.Period.AlgebraicCoefficients
import OAI.AlgebraicGeometry.ZilberPink.Period.ConnectionEvaluation

@[expose] public section
noncomputable section
namespace JSP1045.Prym

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration FlagRealization GeometricDetection
open Period Availability Nonstandard Transport Function

/-- Another system on exactly the same marked affine open. -/
structure Companion (X : SystemData) where
  n : FI
  V : Panel 2 X.X.H n
  weight : n → ℤ
  grade : n → ℤ
  ω : Form X.i n
  bud : ℕ

def primary (X : SystemData) : Companion X :=
  ⟨X.X.n,X.X.V,X.X.weight,X.X.grade,X.X.ω,X.X.bud⟩

namespace Companion
variable {X : SystemData} (Y : Companion X)
def data : SystemData := ⟨X.i, X.X.H,X.X.coord,Y.n,Y.V,Y.weight,Y.grade,Y.ω,
  X.X.patch,X.X.U,X.X.lift,Y.bud⟩

def branch : Branch X Y.data where
  cut := id
  send := id
  jump := id
  fields := le_rfl
  pos _ := rfl
  here _ h := h
  spec _ := ⟨rfl,rfl,rfl⟩

section
variable [M : World] [Arith M] {S : Scale} (g : JumpContext S ☆X)

abbrev family : TangentFamily S (InternalSystem.rank ☆(Y.data)) :=
  fun p D => ✧(atTangent Y.data ⬡(g.x) ⬡(g.j p) ⬡(g.v D))

abbrev panel : InternalLogPanel ☆X (InternalSystem.rank ☆(Y.data)).E :=
  ✧(FlagRealization.LogPanel.plain Y.V)

end

theorem child : ∀ᵂ M, ∀ {S : Scale} (g : JumpContext S ☆X),
    ∃ h : JumpContext S ☆(Y.data), g.low ⊆ h.low ∧ h.root = Y.family g := by
  eventually M =>
  intro S g
  obtain ⟨b,hb⟩ : ∃ b : ★(Branch ⬡(☆X) ⬡(☆(Y.data))), ☆(b = Y.branch) := by
    transfer; exact ⟨_,rfl⟩
  obtain ⟨h,c⟩ := ‡FlagRealization.child g b
  refine ⟨h,c.low,?_⟩
  funext p D
  have m := c.move p D
  transfer +merge [m,hb]
  rw [m.1,m.2.1,m.2.2,hb]
  rfl

theorem stage (X : SystemData) (good : X.X.Good) :
    ∀ᵂ M, ∀ {S : Scale} (g : JumpContext S ☆X), ∃ t, TangentStage S ☆X g.x g.j t := by
  eventually M =>
  intro S g
  exact ‡GeometricDetection.tangentStage (‡(limitedSize_fixed X good))
    (by transfer; exact good) g.stage

theorem read (good : Y.data.X.Good) :
    ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] [IndexWorld M] {S : Scale}
      [LocalComparison S.twist] [Finite (InternalSystem.rank ☆(Y.data)).E]
      (g : JumpContext S ☆X) (t : Test S ☆X) (_ : S.Pick), Through g.x t →
      ∃ u : Reading g t (Y.family g), u.U = Y.panel := by
  eventually M =>
  intro _ _ _ S _ _ g t p th
  refine ⟨⟨Y.panel,?_,?_⟩,rfl⟩
  · intro q D
    have e := (th D).1
    have m := ‡tempo_unique (th D).2 (g.tempo D)
    transfer +merge [e,m]
    rw [← e,← m]
    exact FlagRealization.LogPanel.valid_raw good ..
  · obtain ⟨h,_,e⟩ := ‡(Y.child) g
    obtain ⟨t',c⟩ := ‡(stage Y.data good) h
    have l := ‡(limitedSize_fixed Y.data good)
    have := h.stage.closed
    obtain ⟨A,beat⟩ := ‡exists_baseConnection l (‡formIn_of_isAlgClosed _ l) h.stage.place
    obtain ⟨_,⟨f,w,a,s,_⟩,_⟩ := ‡FlagRealization.core h p (by transfer; exact good) l (‡through c) beat
    rw [← e]
    exact ⟨f,w,a,s⟩

end Companion
end JSP1045.Prym
#print axioms JSP1045.Prym.Companion.read
