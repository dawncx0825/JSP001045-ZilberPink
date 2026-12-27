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

theorem AntiMarking.join [Smooth Z.π] [IsProjective Z.π]
    (M : AntiMarking X j R) (N : AntiMarking Y k S)
    (f : Pass T H) (g : Pass T J)
    (a : Cart (Sp.map f.ψ) Z X) (b : Cart (Sp.map g.ψ) Z Y)
    (ha : a.Comm a l j) (hb : b.Comm b l k) (s : T.Mark) :
    ∃ C : Matrix m n ℚ, Function.Bijective C.mulVec ∧
      (∀ x, N.pulledCoord g b s (C *ᵥ x) = M.pulledCoord f a s x) ∧
      ∀ q : T.Route (T.loc s) (T.loc s),
        C.map ρ * (R.tr _ _ (f.sendLift s s q)).val =
        (S.tr _ _ (g.sendLift s s q)).val * C.map ρ := by
  obtain ⟨M',hm⟩ := M.cart f a ha
  obtain ⟨N',hn⟩ := N.cart g b hb
  obtain ⟨C,c,h,t⟩ := M'.matching N' s
  exact ⟨C,c,fun x => by rw [← hn,← hm,h],t⟩

variable {K : Hall} {U : SNC K.A} {I : Type}
    {z : I → (base (Sp K.A) ⟶ U.U)} {L : ℕ}
    {D A : MarkedSmoothing U z L} {r : ℕ} {V : Coeff A.C.star.U.H (Fin r)}

theorem MarkedSmoothing.Source.anti (h : D.Source A V) :
    Nonempty (AntiMarking A.cov.curve A.cov.flip V.toArithmeticSystem) := by
  obtain ⟨f,a,Q,_,ha,d,hv⟩ := h
  have : Smooth A.cov.curve.π := A.cov.smooth
  have := A.cov.proj_curve
  obtain ⟨M⟩ := d.anti
  obtain ⟨N,_⟩ := M.cart f a ha
  rw [hv.arithmetic]
  exact ⟨N⟩

end JSP1045.Prym
#print axioms JSP1045.Prym.AntiMarking.join
#print axioms JSP1045.Prym.MarkedSmoothing.Source.anti
