import JSP1045.SliceSpread
import JSP1045.MarkSpread

/-! Simultaneous spreading of a one-dimensional smooth affine source,
its compactification, the map and the marked sections. -/
noncomputable section
namespace JSP1045.BettiFrame.Family
open AlgebraicGeometry CategoryTheory Filter
open OAI.NumberTheory.Transcendence Spread SFT

variable {I : Type} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    {S : Tower (WithTop I)} [S.Good] {B : Scheme.{0}}
    {Y : SFT B} {J : Type} [Finite J]

private lemma lift_uniform {c : I} {b : ∀ i : Scope c, S.obj i.idx ⟶ B}
    (hb : FixedBase S b) (fp : IsFP Y.π) (y : base B ⟶ Y) :
    (Unif.base S c).Hom (hb.baseChange Y fp)
      (fun i => (Cart.base (b i)).liftMap (Y.cart _) y) := by
  intro i j h
  unfold Cart.Comm
  apply (Y.cart (b i)).pb.hom_ext
  · rw [Category.assoc, Category.assoc,
      hb.unif_comp (fun i => Y.cart (b i)) fp h, Cart.liftMap_hom, Cart.liftMap_hom]
    change b j ≫ y.hom = S.map (Scope.mono_idx h) ≫ b i ≫ y.hom
    rw [← Category.assoc, hb h]
  · simp; rfl

set_option maxHeartbeats 650000 in
theorem tower_curve (b : ∀ i, S.obj i ⟶ B)
    (hb : ∀ {i j} (h : i ≤ j), S.map h ≫ b i = b j)
    (y : J → (base B ⟶ Y)) (fp : IsFP Y.π)
    (U : SFT (S.obj ⊤)) (sn : ∃ P : SnPair (S.obj ⊤), P.U = U)
    (ufp : IsFP U.π) (sm : Smooth U.π) (aff : IsAffineHom U.π)
    (dim : ∀ t, U.π.rdim t = 1)
    (f : U ⟶ Y.baseChange (b ⊤)) (x : J → (base (S.obj ⊤) ⟶ U))
    (eq : ∀ j, x j ≫ f = (Cart.base (b ⊤)).liftMap (Y.cart _) (y j)) :
    ∀ᶠ i : I in atTop, ∃ (P : SnPair (S.obj ↑i))
      (g : P.U ⟶ Y.baseChange (b ↑i)) (z : J → (base (S.obj ↑i) ⟶ P.U))
      (a : Cart (S.map le_top) U P.U)
      (r : Cart (S.map le_top) (Y.baseChange (b ⊤)) (Y.baseChange (b ↑i))),
      IsAffineHom P.U.π ∧ (∀ t, P.U.π.rdim t = 1) ∧
      a.Comm r f g ∧ (∀ j, (Cart.base _).Comm a (x j) (z j)) ∧
      (∀ j, z j ≫ g = (Cart.base (b ↑i)).liftMap (Y.cart _) (y j)) ∧
      r.hom ≫ (Y.cart (b ↑i)).hom = (Y.cart (b ⊤)).hom := by
  obtain ⟨c,l,⟨u⟩⟩ := (spread_obj S U ufp).exists
  have fixed : FixedBase S (fun i : Scope c => b i.idx) := fun _ _ h => hb (Scope.mono_idx h)
  have ha := spread_marked_arrow u (fixed.baseChange Y fp) f x _
    (fun j => lift_uniform fixed fp (y j)) eq
  have hs := SnPairSpread.eventual u sn
  have hf := u.spread @IsAffineHom aff
  have hr := u.cartesian.spread_rdim u.lfp (· = 1) sm dim
  refine From.start c ((ha.and (hs.and (hf.and hr)).from_scope).mono fun i hci h => ?_)
  obtain ⟨⟨P,e⟩,g,d⟩ := h.2 ⊥
  change P.U = l.val (Scope.of i hci) at e
  refine ⟨P,?_⟩
  rw [e]
  obtain ⟨m,z,hm,hz,hy⟩ := h.1
  exact ⟨m,z,u.cart (i := Scope.of i hci) le_top,
    (fixed.baseChange Y fp).cart (i := Scope.of i hci) le_top,
    g,d,hm,hz,hy,fixed.unif_comp (fun k => Y.cart (b k.idx)) fp
      (i := Scope.of i hci) le_top⟩

end JSP1045.BettiFrame.Family
#print axioms JSP1045.BettiFrame.Family.tower_curve
