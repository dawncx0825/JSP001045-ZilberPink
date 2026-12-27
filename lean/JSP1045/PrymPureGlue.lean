import JSP1045.PrymPureSpec
import JSP1045.PrymPureDeck
import JSP1045.PrymPureAnti
import JSP1045.PrymPureModerate

/-! Construction of the H¹-panel and its integral anti-invariant
subpanel on the given punctured chart, assuming de Rham freeness. -/
noncomputable section
namespace JSP1045.Prym
open OAI.NumberTheory.Transcendence
open AlgebraicGeometry CategoryTheory Module Cell
open Geo PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients
open JSP1045.BettiFrame JSP1045.BettiFrame.Family

set_option maxHeartbeats 32000

private theorem injective_flip {A : Type} [CommRing A] {Y : SchFT A} {j : Y ⟶ Y}
    (sq : j ≫ j = 𝟙 Y) (x : (Sp A).pt ℂ) :
    Function.Injective (pullB x ℚ 1 (singleMap j)) := by
  let T := pullB x ℚ 1 (singleMap j)
  have e : T.comp T = LinearMap.id := by
    rw [show T = pullS (SFT.anFunctor x) ℚ 1 (singleMap j) from rfl,
      ← pullS_comp,← singleMap_comp,sq,singleMap_id,pullS_id]
  have h : Function.LeftInverse T T := fun v => DFunLike.congr_fun e v
  exact h.injective

variable {H : Hall} (Y : SchFT H.A) (j : Y ⟶ Y)
theorem pure_of_frame [Smooth Y.π] [IsProjective Y.π]
    [Mixed] [BettiMarkingLaws] [ConnectingMapLaws]
    [Module.Free H.A (antiN (H := H) Y j)] (sq : j ≫ j = 𝟙 Y) (n : ℕ)
    (m : Marking H (Fin n) (single Y) 1) (b : Basis (Fin n) H.A ((single Y).HN 1))
    (R : Panel 2 H (Fin n)) (l : m.Lattice) (fr : m.DefinesPeriodFrame b R)
    (i : R.Integral) (hb : R.BettiIntegral) (snd : R.Sound) : PurePanel H Y j := by
  have inj := injective_flip sq (H.seat (H.loc H.zero))
  obtain ⟨τ,t,td,tb⟩ := slice_arrow (H := H) (n := Fin n) (l := Fin n)
    (p := 2) (X := single Y) (Y := single Y) (i := 1) (m := m) (k := m) (R := R) (S := R)
    (d := b) (d' := b) fr fr (singleMap j) H.zero inj
  have := IsProjective.isQuasiProjective Y.π
  have g : Moderate R.P := PanelGrowth.single_moderate (H := H) (Y := Y) (n := Fin n) (W := R) m b fr.period snd hb
  obtain ⟨k,Q,f,hf,e,r⟩ := Pure.anti_panel (H := H) (n := Fin n) (X := R)
    (V := (single Y).HN 1) (T := pullN 1 (singleMap j)) (b := b) τ td snd i hb g
  exact ⟨n,m,b,R,τ,k,Q,f,l,fr,snd,i,hb,g,t,td,tb,hf,e,r⟩

end JSP1045.Prym
#print axioms JSP1045.Prym.pure_of_frame
