/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/
  OAI/NumberTheory/Transcendence/PeriodBounds/GeometricFamilies/Marking/Systems.lean
  OAI/NumberTheory/Transcendence/IteratedPeriods/Kummer/Global/MarkedPairs.lean
Changes for JSP1045. Work with arithmetic transport directly, before
weight flatness and the choice of de Rham frame. Allow coincident sections.
-/
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Functoriality
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads
import OAI.NumberTheory.Transcendence.MixedTate.Nori.MarkMore
import OAI.NumberTheory.Transcendence.Geo.Deligne.BaseChange
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange

noncomputable section
namespace JSP1045.BettiFrame.Family
open OAI.NumberTheory.Transcendence
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix Module
open PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems Cell IteratedPeriods

section
open SFT
variable {A : Type} [CommRing A] [Algebra ℚ A] (I : Type) [Finite I]

private def markPull (f : Sp A ⟶ Sp ℚ) :
    Cart f (markObj (Sp A) I) (markObj (Sp ℚ) I) :=
  let e := (Sigma.mapIso fun _ : I => (baseChangeBaseIso f).symm) ≪≫
    (PreservesCoproduct.iso (baseChangeFunctor f) fun _ : I => base (Sp ℚ)).symm
  ((Cart.ofIso e).comp ((markObj (Sp ℚ) I).cart f)).cast (Category.id_comp f)

theorem marks_projective : IsProjective (markObj (Sp A) I).π :=
  IsProjective.of_isPullback (markPull I (Sp.map (algebraMap ℚ A))).pb
    (inferInstanceAs (IsProjective (markObj (Sp ℚ) I).π))

variable {I}
theorem compatible (P : SNC A) (u : I → (base (Sp A) ⟶ P.U)) :
    Compatible (P.U.markCell u) := by
  have : IsProjective (markObj (Sp A) I).π := marks_projective I
  let a : SnPair.compact (markObj (Sp A) I) ⟶ P :=
    ⟨markMap u ≫ P.j, markMap u, (Category.id_comp _).symm⟩
  exact Compatible.pair a

end

variable {H : Hall} {X Y : Cell (SchFT H.A)} {i : ℤ} {p : ℕ} [Fact p.Prime]
    {n l : Type} [Fintype n] [DecidableEq n] [Fintype l] [DecidableEq l]
    {m : Marking H n X i} {k : Marking H l Y i}
    {R : ArithmeticSystem p H n} {S : ArithmeticSystem p H l}

section
variable [BettiMarkingLaws]

theorem integralFamily (P : SNC H.A) {I : Type} [Finite I]
    (u : I → (SFT.base (Sp H.A) ⟶ P.U)) :
    ∃ (r : ℕ) (m : Marking H (Fin r) (P.U.markCell u) 1), m.Lattice ∧
      ∀ p : ℕ, ∀ [Fact p.Prime], ∃ R : ArithmeticSystem p H (Fin r),
        m.DefinesArithmeticTransport R ∧ R.Integral ∧ R.BettiIntegral := by
  have hx := BettiMarkingLaws.solid (compatible P u)
  obtain ⟨r,m,hm⟩ := BettiMarkingLaws.lattice H hx 1
  refine ⟨r,m,hm,?_⟩
  intro p _
  obtain ⟨R,hR,-⟩ := BettiMarkingLaws.rod p hx m
  exact ⟨R,hR,BettiMarkingLaws.integral hR hm⟩

local notation "pt" s:arg => H.seat (H.loc s)

omit [Fintype n] [DecidableEq n] [DecidableEq l] in
/-- Pullback along a family morphism in two flat Betti markings
is represented by a single rational matrix throughout the cover. -/
theorem pull_flat (hX : Compatible X) (hY : Compatible Y)
    (m : Marking H n X i) (k : Marking H l Y i) (f : Y ⟶ X) :
    ∃ β : Matrix l n ℚ, ∀ s, Expresses β (pullB (pt s) ℚ i f ∘ m.b s) (k.b s) := by
  let β := (k.b H.zero).toMatrix (pullB (pt H.zero) ℚ i f ∘ m.b H.zero)
  have hβ : Expresses β (pullB (pt H.zero) ℚ i f ∘ m.b H.zero) (k.b H.zero) := Expresses.basis ..
  have a := BettiMarkingLaws.solid hX
  have b := BettiMarkingLaws.solid hY
  refine ⟨β,fun s => ?_⟩
  let r : Path.Homotopic.Quotient H.zero s := .mk (PathConnectedSpace.somePath _ _)
  let t := r.map (H.seat.comp H.loc)
  apply (hβ.map (b.tr ℚ i t).toLinearMap).congr _ (BettiMarkingLaws.move b k r)
  intro j
  exact (b.pullS_tr ℚ i a t f (m.b H.zero j)).symm.trans
    (congrArg (pullB (pt s) ℚ i f) (BettiMarkingLaws.move a m r j))

end
end JSP1045.BettiFrame.Family
#print axioms JSP1045.BettiFrame.Family.integralFamily
#print axioms JSP1045.BettiFrame.Family.pull_flat
