import JSP1045.PrymFlexiblePull
import JSP1045.PrymFlexibleCover
import JSP1045.PrymStrongData

/-! Change the ground curve along an arbitrary pass before spreading
out period frames. This does not require any denominator for the outer
variation to survive along the chosen inner section. -/
noncomputable section
set_option maxHeartbeats 440000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory SFT Function
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open MarkedSmoothing HallTile

variable {K H J T : Hall}

private lemma strong_transfer_cart {f : Pass T J} {Y Z : SchFT T.A} {X : SchFT J.A}
    {a : Y ⟶ Y} {b : Z ⟶ Z} {c : X ⟶ X} (eq : Y = Z) (he : HEq a b)
    (j : Cart (Sp.map f.ψ) Z X) (hj : j.Comm j b c) :
    ∃ k : Cart (Sp.map f.ψ) Y X, k.Comm k a c := by
  subst Z
  obtain rfl := eq_of_heq he
  exact ⟨j,hj⟩

variable {X : SNC K.A} {z : Fin 0 → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    (m : MarkedPolynomial X z N) (W : BranchSystem m.L m.s m.h X.bar.π)
    {u : Pass J K} {B : FreeBase (hallChart J) W.ι}
    (P : InteriorCover W u B) (g : Pass H J) (o : Hom H B.Y.H)

theorem inner_cover_exact (flex : B.Flexible) (base : B.x.comp o = g.toHom) (zero : o.ψ B.t = 0) :
    let b := u.comp g
    let Y := X.baseChange (Sp.map b.ψ)
    let m' := Repoint.polynomial m b
    let W' := Repoint.branches (W.pull (X.bar.cart (Sp.map b.ψ)).pb)
      (Repoint.line m b) (Repoint.main m b) (Repoint.auxiliary m b)
    ∃ (D : Hall) (w : Pass D H) (C : FreeBase (hallChart D) W.ι)
      (Q : InteriorCover W' w C), w.Principal ∧ w.Pointed ∧ C.Flexible ∧
      (IsUnit (B.time ^ 2 - 1) → IsUnit (C.time ^ 2 - 1)) ∧
      StrongTrace C Q.curve Q.flip B o P.curve P.flip := by
  dsimp only
  obtain ⟨D,w,C,d,op,pt,rad,k,close⟩ := flex.first g o base zero
  obtain ⟨v,sl,comm⟩ := rad.onStar
  obtain ⟨R,j,hj⟩ := P.rechart (X := X.bar) sl
  let b := u.comp g
  let R' : InteriorCover W (b.comp w) C := R
  obtain ⟨Q,eq,he⟩ := R'.align (X := X.bar) (Z := X.bar.baseChange (Sp.map b.ψ))
    (X.bar.cart (Sp.map b.ψ)) (Repoint.line m b) (Repoint.main m b) (Repoint.auxiliary m b)
  obtain ⟨a,ha⟩ := strong_transfer_cart (f := v) eq he j hj
  refine ⟨D,w,C,Q,op,pt,k,?_,w,d,v,a,op,pt,ha,rad.time,comm,?_,close⟩
  · intro h
    simpa only [map_sub,map_pow,map_one,sl.time] using h.map v.ψ
  rw [base,← Hom.comp_assoc g.toHom]
  exact rad.base.symm

end JSP1045.Prym
#print axioms JSP1045.Prym.inner_cover_exact
