import JSP1045.PrymAntiMatch
import JSP1045.PrymAntiCart
import JSP1045.PrymAntiFrame

/-! Identify the two anti-invariant systems on an actual inner
smoothing by the rational coordinate change on one fiber. -/
noncomputable section
set_option maxHeartbeats 230000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Matrix Function Module SFT
open OAI.NumberTheory.Transcendence Cell PeriodBounds GeometricFamilies MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Coefficients
local notation "ρ" => algebraMap ℚ ℚ_[2]

variable {H J T : Hall} {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {R : ArithmeticSystem 2 H n} {S : ArithmeticSystem 2 J m}
    {X : SchFT H.A} {j : X ⟶ X} {Y : SchFT J.A} {k : Y ⟶ Y}
    {Z : SchFT T.A} {l : Z ⟶ Z}

theorem AntiMarking.match_cart [Smooth X.π] [IsProjective X.π]
    (M : AntiMarking X j R) (N : AntiMarking Y k S)
    (v : Pass H J) (a : Cart (Sp.map v.ψ) X Y)
    (h : a.Comm a j k) (s : H.Mark) :
    ∃ C : Matrix m n ℚ, Function.Bijective C.mulVec ∧
      (∀ x, N.pulledCoord v a s (C *ᵥ x) = (M.coord s x).val) ∧
      ∀ q : H.Route (H.loc s) (H.loc s),
        C.map ρ * (R.tr _ _ q).val =
        (S.tr _ _ (v.sendLift s s q)).val * C.map ρ := by
  obtain ⟨N',eq⟩ := N.cart v a h
  obtain ⟨C,c,t,r⟩ := M.matching N' s
  exact ⟨C,c,fun x => by rw [← eq,t],r⟩

end JSP1045.Prym
#print axioms JSP1045.Prym.AntiMarking.match_cart
