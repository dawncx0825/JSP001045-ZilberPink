import JSP1045.PrymDivProbe
/-! The involution of the interior curve and its action in rational
cohomology commute with the comparison on every marked fiber. -/
noncomputable section
set_option maxHeartbeats 360000
namespace JSP1045.Prym.InteriorCover
open AlgebraicGeometry CategoryTheory Scheme Set Filter
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems MumfordTate.M Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients
open scoped unitInterval

variable {K J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}
    (P : InteriorCover W u C)


def flip : P.curve ⟶ P.curve :=
  ⟨P.D.universal.deck,show P.D.universal.deck ≫ P.D.p ≫ P.p = P.D.p ≫ P.p by
    rw [← Category.assoc,P.D.universal.deck_p]⟩

def tau (x : C.star.U.Pt) : Module.End ℚ (P.betti x) :=
  Cell.pullS (SFT.anFunctor (C.star.U.H.seat x)) ℚ 1 (Cell.singleMap P.flip)

namespace Comparison

variable {P} {Y : SchFT ℂ} {«σ» : K.A →+* ℂ}
    {b : SFT.Cart (Sp.map «σ») Y X} {D : W.system}
    {B : Type} [TopologicalSpace B] [T2Space B] {e : (W.ι → ℂ) ≃ₜ B × ℂ}
    [Smooth X.π] [IsProper X.π] [IsLocallyNoetherian X.X]
    {x : C.star.U.Pt} (M : P.Comparison D)
    {a : (W.packet b D e).good}
    (ha : P.proj.pt (C.star.U.H.seat x) = W.atParam e («σ» := «σ») a.val)



abbrev packetDeck (b : SFT.Cart (Sp.map «σ») Y X) (D : W.system)
    (e : (W.ι → ℂ) ≃ₜ B × ℂ) :=
  DoubleCover.deck W.w X.π (Sp.pt «σ») D e (W.packet b D e) (fun _ => rfl)

include ha in
lemma equivariant (y : cohom ℚ ((W.packet b D e).Y a) 1) :
    P.tau x (M.identify (a := a) ha y) =
      M.identify (a := a) ha ((packetDeck b D e).star a y) := by
  apply (Cell.singleS (SFT.anFunctor (C.star.U.H.seat x)) ℚ 1 P.curve).injective
  rw [tau,Cell.singleS_pullS]
  let m := Cell.singleS (SFT.anFunctor (C.star.U.H.seat x)) ℚ 1 P.curve
  let g : C(P.curve.pt (C.star.U.H.seat x), (W.packet b D e).Y a) :=
    ⟨M.fiber (a := a) ha,(M.fiber (a := a) ha).continuous⟩
  let j := ((SFT.anFunctor (C.star.U.H.seat x)).map P.flip).hom
  let k := (packetDeck b D e).fiber a
  have hc : g.comp j = k.comp g := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    apply Subtype.ext
    change M.j.pt (P.D.universal.deck.pt z.val) = D.universal.deck.pt (M.j.pt z.val)
    erw [← pt.pt_comp,M.deck,pt.pt_comp]
  exact (congrArg (pullH ℚ j 1) (m.apply_symm_apply (pullH ℚ g 1 y))).trans
    (((pullH_comp_apply ℚ g j y).symm.trans ((congrArg (fun f => pullH ℚ f 1 y) hc).trans
      (pullH_comp_apply ℚ k g y))).trans (m.apply_symm_apply (pullH ℚ g 1 (pullH ℚ k 1 y))).symm)

end Comparison
end JSP1045.Prym.InteriorCover
#print axioms JSP1045.Prym.InteriorCover.Comparison.equivariant
