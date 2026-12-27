/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors), Period/PlusTateGood.
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Period/PlusTateGood.lean
Changes for JSP1045. Isolate the Tate line over a given chart and use
two independent realizations to form an extended system.
-/
module

public import JSP1045.PrymMeasured
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.Pairing
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.TateAdjunction
import all OAI.AlgebraicGeometry.ZilberPink.Period.PlusTateGood
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMapsResults

@[expose] public section
noncomputable section
namespace JSP1045.Prym

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FlagInterpolation
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration FlagRealization
open Period DegreeEstimates Jacobi.PeriodGeneration Coefficients Availability Nonstandard

variable {i : FI} {X : SystemData}

def line (X : SystemData) : Companion X :=
  ⟨FI.of Unit,.tate _ _ 1,fun _ => -2,fun _ => -1,0,3⟩

theorem good_line (h : X.X.Good) (hi : Complex.I ∈ X.X.H.E) : (line X).data.X.Good := by
  have ht : (Panel.tate 2 X.X.H 1).Sound := by
    let := OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.HorizontalClosure.holds
    exact Panel.Sound.powers ..
  refine {
    adjoin := h.adjoin
    four := LevelFour.powers (n := Unit) hi 1
    W := fun _ p => step_W_std (-1) p
    F := fun s => step_F_push (-1) ((Panel.tate 2 X.X.H 1).P s)
    weight := fun _ => by change (-3 : ℤ) ≤ -2 ∧ -2 ≤ 3; decide
    grade := fun _ => by change (-3 : ℤ) ≤ -1 ∧ -1 ≤ 3; decide
    sound := ht
    coeff := by intros u r c m; change (0 : MvPolynomial X.i ℂ).coeff m ∈ X.X.H.E; rw [AddMonoidAlgebra.coeff_zero]; exact X.X.H.E.zero_mem
    gives := tate_gives X.X.coord
    adapted := by intros u r c _; rfl
    finite := h.finite
    cover := h.cover
    sa := h.sa
    isOpen := h.isOpen
    preconnected := h.preconnected
    section_lift := h.section_lift
    continuousOn := h.continuousOn
    growth := ?_
  }
  intro j x hx
  exact (tate_size (X.X.lift j x)).trans (pow_le_pow_left₀ (by norm_num) (by simp) 3)

variable [Tangent.Current]

theorem native_plus {A : AffineSystem i} (real : Native RealizableData A)
    (t : Native RealizableData (line ⟨i,A⟩).data.X) : Native RealizableData A.plusTate := by
  let X := SystemData.mk i A
  let Z := withTate X
  have split : Split Z X (line X).data (forgetTate X) (line Z).branch := by
    refine ⟨rfl,fun x j v => heq_of_eq ?_⟩
    have hl : restrictTangent Z (line X).data (line Z).branch x j v = tate j := by
      unfold restrictTangent atTangent tate
      congr 1
      change (0 : Form X.i Unit).atVec _ _ = _
      simp [Form.atVec]
    rw [hl]
    exact atTangent_withTate X x j v
  unfold Native at real t ⊢
  eventually M =>
  have hr := ‡real
  have ht := ‡t
  intro _ _
  refine ‡realizableData_split ☆Z ☆X ☆((line X).data) ?_ hr ht
  transfer
  exact ⟨_,_,split⟩

end JSP1045.Prym
#print axioms JSP1045.Prym.good_line
#print axioms JSP1045.Prym.native_plus
