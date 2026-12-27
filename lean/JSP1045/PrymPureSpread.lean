import JSP1045.PrymPureOpen
import JSP1045.PrymPureSpec
import JSP1045.PrymBaseChange
import JSP1045.MarkRealization

/-! A single denominator trivializes the full and anti-invariant
de Rham modules of a projective family after any compatible change
of base inverting that denominator. -/
noncomputable section
namespace JSP1045.Prym.Pure
open AlgebraicGeometry CategoryTheory Module Function
open OAI.NumberTheory.Transcendence Geo Cell
open PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open JSP1045.BettiFrame JSP1045.BettiFrame.LogModel

lemma flip_involutive {A : Type} [CommRing A] {Y : SchFT A} {j : Y ⟶ Y}
    (h : j ≫ j = 𝟙 Y) : Involutive (pullN 1 (singleMap j)) := by
  intro x
  rw [← pullN_comp,← singleMap_comp,h,singleMap_id,pullN_id]

def FreePanels (H : Hall) (Y : SchFT H.A) (j : Y ⟶ Y) : Prop :=
  Module.Free H.A ((single Y).HN 1) ∧ Module.Free H.A (antiN (H := H) Y j)

lemma cohom_comm {R S : Type} [CommRing R] [CommRing S]
    {Y : Cell (SchFT R)} {Z : Cell (SchFT S)} {j : Y ⟶ Y} {i : Z ⟶ Z}
    {σ : R →+* S} (a : Along Z Y (Sp.map σ)) (co : a.Comm a i j) (x : Y.HN 1) :
    pullN 1 i (a.pullN 1 x) = a.pullN 1 (pullN 1 j x) := by
  rw [pullN_apply,Along.pullN_apply,Along.pullN_apply,pullN_apply]
  exact Cx.square_H_apply (co.pull (Nbase σ)) x

lemma spread_cell [Mixed] [LogFam.EvalFacts] {H : Hall}
    (Y : Cell (SchFT H.A)) (hc : Compatible Y)
    (j : Y ⟶ Y) (h : Involutive (pullN 1 j)) :
    ∃ r : H.A, r ≠ 0 ∧ ∀ {K : Hall} (f : Pass K H), IsUnit (f.ψ r) →
      ∀ {Z : Cell (SchFT K.A)} (i : Z ⟶ Z), Involutive (pullN 1 i) →
        ∀ a : Along Z Y (Sp.map f.ψ), a.IsCart → a.Comm a i j →
          Module.Free K.A (Z.HN 1) ∧ Module.Free K.A (minus (pullN 1 i)) := by
  have : IsNoetherianRing H.A := Algebra.FiniteType.isNoetherianRing H.E _
  have := (period_test (K := H) hc 1).1
  obtain ⟨r,hr,d⟩ := spread_minus (R := H.A) (V := Y.HN 1) (f := pullN 1 j) h
  refine ⟨r,hr,?_⟩
  intro K f unit Z i hi a hc' co
  have bc := base_change (K := H) (H := K) (f := a) hc' hc 1
  exact d (S := K.A) f.ψ unit (W := Z.HN 1) (a.pullN 1)
    bc (pullN 1 i) hi (cohom_comm a co)

theorem spread_family [Mixed] [LogFam.EvalFacts] {H : Hall} (Y : SchFT H.A) [Smooth Y.π] [IsProjective Y.π]
    (j : Y ⟶ Y) (h : j ≫ j = 𝟙 Y) :
    ∃ r : H.A, r ≠ 0 ∧ ∀ {K : Hall} (f : Pass K H), IsUnit (f.ψ r) →
      ∀ {Z : SchFT K.A} (i : Z ⟶ Z), i ≫ i = 𝟙 Z →
        ∀ a : SFT.Cart (Sp.map f.ψ) Z Y, a.Comm a i j → FreePanels K Z i := by
  have hc : Compatible (single Y) := Compatible.single (SnPair.compact Y)
  obtain ⟨r,hr,d⟩ := spread_cell (H := H) (single Y) hc (singleMap j) (flip_involutive h)
  refine ⟨r,hr,?_⟩
  intro K f unit Z i hi a co
  exact d (K := K) f unit (Z := single Z) (singleMap i) (flip_involutive hi)
    (Along.singleCart a) (Along.isCart_singleCart a) (Along.comm_singleCart co)

end JSP1045.Prym.Pure
#print axioms JSP1045.Prym.Pure.spread_family
