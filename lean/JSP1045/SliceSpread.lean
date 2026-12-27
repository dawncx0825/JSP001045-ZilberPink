import OAI.NumberTheory.Transcendence.Geo.Spread.Unif

/-! Spread an arrow and a finite family of marked sections through it.
The sections of the target are already specified on the tower. -/
noncomputable section
namespace JSP1045.BettiFrame.Family
open AlgebraicGeometry CategoryTheory Filter
open OAI.NumberTheory.Transcendence Spread SFT

variable {I : Type} [Preorder I] [IsDirectedOrder I] {c : I}
    {S : Tower (WithTop I)} [S.Good]
    {X Y : ∀ i : Scope c, SFT (S.obj i.idx)}
    (U : Unif S X) (V : Unif S Y) {J : Type} [Finite J]

set_option maxHeartbeats 600000 in
theorem spread_marked_arrow (f : X ⊤ ⟶ Y ⊤)
    (x : J → (base (S.obj ⊤) ⟶ X ⊤))
    (y : ∀ _ : J, ∀ i, base (S.obj i.idx) ⟶ Y i)
    (hy : ∀ j, (Unif.base S c).Hom V (y j)) (eq : ∀ j, x j ≫ f = y j ⊤) :
    From c fun d hd =>
      let i := Scope.of d hd
      ∃ (g : X i ⟶ Y i) (z : J → (base (S.obj i.idx) ⟶ X i)),
        (U.cart (le_top (a := i))).Comm (V.cart le_top) f g ∧
        (∀ j, (Cart.base (S.map le_top)).Comm (U.cart (le_top (a := i))) (x j) (z j)) ∧
        ∀ j, z j ≫ g = y j i := by
  have hx := From.all fun j => (Unif.base S c).spread_hom U (x j)
  refine ((U.spread_hom V f).and hx).bind ?_
  rintro b hb ⟨⟨l,hl⟩,h⟩
  unfold Lifts at h
  choose r hr using h
  have he := From.all fun j =>
    (((hr j).comp hl).eq ((hy j).res hb) (eq j)).from_scope
  refine he.mono fun d hd e => ?_
  let k := Scope.of d hd
  exact ⟨l.val k,fun j => (r j).val k,hl.comm (le_top (a := k)),
    fun j => (hr j).comm (le_top (a := k)), fun j => e j ⊥⟩

end JSP1045.BettiFrame.Family
#print axioms JSP1045.BettiFrame.Family.spread_marked_arrow
