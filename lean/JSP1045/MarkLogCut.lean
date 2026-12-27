/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/
OAI/NumberTheory/Transcendence/IteratedPeriods/LogForms/{Filtration,Comparison}.lean
  and PeriodSystems/FilteredComparison/{Bundle,BaseChange}.lean
Changes for JSP1045. Specialize to cells on smooth affine parameter spaces.
-/
import JSP1045.MarkLogBase
import OAI.NumberTheory.Transcendence.Geo.Cx.RBCExact
import JSP1045.MarkLogSplit

noncomputable section
namespace JSP1045.BettiFrame.LogModel
open OAI.NumberTheory.Transcendence
open AlgebraicGeometry CategoryTheory Geo
variable {A B n : Type} [CommRing A] [CommRing B] {i : ℤ}

section

variable (X : Cell (SNC A)) (t : A →+* B) (p : ℤ)

/-- Cohomology of the degree filtration piece. -/
abbrev FH (i : ℤ) := (X.coh (LogF A p)).H i

/-- Inclusion-induced map. -/
def inc (i : ℤ) : FH X p i →ₗ[A] LH X i :=
  (X.cohNat (Loginc A p)).HLinear (Cell.cohNat_linear (Loginc_linear _)) i

/-- Pullback on the filtration piece. -/
abbrev filteredBase :
    X.coh (LogF A p) ⟶ₖ (outer X t).coh (LogF B p) :=
  X.cohAlong (SnPair.baseChangeFunctor (Sp.map t))
    (logsBase (DiffSpace.derivedF p) t)

end
attribute [local implicit_reducible] SnPair.baseChangeFunctor
attribute [local instance] Cx.ScalarF.comp'

attribute [local irreducible]
  Cell.coh Cell.cohNat Cx.Hom.H
  DiffSpace.derived DiffSpace.derivedF DiffSpace.incF

/-! ## Criterion for Layers -/

variable (X : Cell (SNC A))

lemma cut_square (t : A →+* B) (p i : ℤ) (x : FH X p i) :
    (base X t).H i (inc X p i x) =
      inc (outer X t) p i ((filteredBase X t p).H i x) := by
  refine Cx.square_H_apply (show
    (base X t).comp (X.cohNat (Loginc A p)) =
      ((outer X t).cohNat (Loginc B p)).comp (filteredBase X t p) from ?_) x
  rw [base, filteredBase, Cell.cohAlong_pre, Cell.cohAlong_post]
  exact congrArg _ (logsMap_base (DiffSpace.incF p) t)

section

variable [LogFam.EvalFacts]

lemma cut_rbc [IsRegularRing A] [IsRegularRing B] (t : A →+* B) (p : ℤ) :
    (filteredBase X t p).RBC t :=
  X.rbc_cohAlong (SnPair.baseChangeFunctor (Sp.map t)) (logsBase (DiffSpace.derivedF p) t)
    (fun j => rbc_app (X.X j) t (.cut p))

lemma bc_step [IsRegularRing A] [IsRegularRing B]
    (t : A →+* B) (p i : ℤ)
    (flat : ∀ j, i < j → Module.Flat A (FH X p j)) :
    IsBC t ((filteredBase X t p).H i) :=
  (cut_rbc X t p).isBC i (.inr flat)


end
/-- Relative log cohomology and its actual filtration as vector bundles:
all degrees.
Base change to regular affines, in particular fields.
Split injections from the filtration pieces. -/
structure FilteredBundle {A : Type} [CommRing A] (X : Cell (SNC A)) : Prop where
  finite (i : ℤ) : Module.Finite A (LH X i)
  projective (i : ℤ) : Module.Projective A (LH X i)
  bc {B : Type} [CommRing B] [IsRegularRing B] (t : A →+* B) (i : ℤ) :
    IsBC t ((base X t).H i)
  split (p i : ℤ) :
    ∃ g : LH X i →ₗ[A] FH X p i, g ∘ₗ inc X p i = LinearMap.id
  filtered {B : Type} [CommRing B] [IsRegularRing B] (t : A →+* B) (p i : ℤ) :
    IsBC t ((filteredBase X t p).H i)
  square {B : Type} [CommRing B] (t : A →+* B) (p i : ℤ) (x : FH X p i) :
    (base X t).H i (inc X p i x) =
      inc (outer X t) p i ((filteredBase X t p).H i x)


end JSP1045.BettiFrame.LogModel
#print axioms JSP1045.BettiFrame.LogModel.cut_square
#print axioms JSP1045.BettiFrame.LogModel.bc_step
