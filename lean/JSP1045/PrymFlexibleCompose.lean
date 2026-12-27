import JSP1045.PrymFlexibleData

/-! Keep the morphism of the full affine charts, its punctured
restriction and the exact collapsed section through every change of
denominator. The two ambient curves need not have the same markings. -/
noncomputable section
set_option maxHeartbeats 175000
namespace JSP1045.Prym.MarkedSmoothing
open AlgebraicGeometry CategoryTheory Function SFT
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi



variable {K H J : Hall} {X : SchFT H.A} {Y : SchFT J.A} {P : SchFT K.A}
    {σ : X ⟶ X} {δ : Y ⟶ Y} {τ : P ⟶ P} {v : Pass H K} {p : Pass J H}

theorem cart_compared (j : Cart (Sp.map p.ψ) Y X) (a : Cart (Sp.map v.ψ) X P)
    (hj : j.Comm j δ σ) (ha : a.Comm a σ τ) :
    ∃ c : Cart (Sp.map (v.comp p).ψ) Y P, c.Comm c δ τ :=
  ⟨(j.comp a).cast (Sp.map_comp p.ψ v.ψ).symm,(hj.trans ha).eq⟩

end JSP1045.Prym.MarkedSmoothing
#print axioms JSP1045.Prym.MarkedSmoothing.cart_compared
