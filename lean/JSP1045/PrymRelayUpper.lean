import JSP1045.PrymRelayLower
import JSP1045.PrymFlexibleResult

/-! Retain the geometric section of the compact moving chart, and the
arithmetic map back down to the same initial marked panel. -/
noncomputable section
set_option maxHeartbeats 470000
namespace JSP1045.Prym.NodeOrbit
open AlgebraicGeometry CategoryTheory Function Module SFT
open OAI.NumberTheory.Transcendence Groups Cell PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Coefficients
open HallTile BettiFrame BettiFrame.Family Central

def Upper (N : ℕ) : Prop :=
  ∀ {H K J T S V : Hall} {I : Type} [Finite I] [Nontrivial I] {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} (F : Family (K := K) M)
    {M' : Moving (completed F.Z) (unmarked (completed F.Z)) N (Sp.pt F.a.J.a.toRingHom)}
    {G : Family (K := F.a.J) M'} {e : Pass V G.a.J}
    (A : Star G e) (he : e.Principal) (g : Pass T A.S) (u : Pass J F.a.J)
    (p : Pass T J) (j₀ : Pass S T) (a : Pass S H)
    {d : ℕ} (W : Panel 2 H (Fin d))
    (E : F.Split) {Y : SNC J.A} {D : SchFT J.A} {i : D ⟶ Y.U}
    {r : Cart (Sp.map u.ψ) Y.U F.Z.U}
    {t : Cart (Sp.map u.ψ) D (nodes (X := F.Z.U) E F.regular)}
    (_ : t.Comm r i (glue E F.regular))
    {l : ℕ} (Q : Panel 2 J (Fin l))
    (k : Marking J (Fin l) (Cell.pair i) 1)
    (b : Basis (Fin l) J.A ((Cell.pair i).HN 1))
    (π : (Q.pull (p.comp j₀)).Map (W.pull a))
    (s : T.Mark) (E' : G.Split)
    {Y' : SNC V.A} {D' : SchFT V.A} {i' : D' ⟶ Y'.U}
    {r' : Cart (Sp.map e.ψ) Y'.U G.Z.U}
    {t' : Cart (Sp.map e.ψ) D' (nodes (X := G.Z.U) E' G.regular)}
    (_ : t'.Comm r' i' (glue E' G.regular))
    {l' : ℕ} {Q' : ArithmeticSystem 2 V (Fin l')}
    {k' : Marking V (Fin l') (Cell.pair i') 1},
    W.Sound → W.Integral → W.BettiIntegral → Moderate W.P →
    (∀ x, X.U.π.rdim x = 1) → PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero))) →
    M'.m = forgetMarks F.m → G.b.bar.hom.lineMap M'.m.L = G.m.L →
    (e.comp A.p).comp g = G.a.zero.comp (u.comp p) →
    A.C.Flexible → u.Pointed → p.Pointed → p.Principal → j₀.Pointed →
    (∀ i, (u.comp (p.comp j₀)).ψ (F.a.coord i) = 0) →
    Injective K.a.toRingHom → Injective z → DenseFinite a → a.Pointed →
    Injective (T.eval s) → Injective S.a.toRingHom → π.Epi → Nontrivial (D.pt (J.seat J.a)) →
    k.Lattice → k.DefinesPeriodFrame b Q → Q.Sound → Q.Integral → Q.BettiIntegral →
    Scalars ℚ_[2] (sailAction Q.toArithmeticSystem (p.lift s)) →
    k'.DefinesArithmeticTransport Q' → Scalars ℚ_[2] (sailAction Q' (A.p.lift A.s)) →
    Generated W

theorem Upper.lower {N : ℕ} (test : Upper N) : Lower N := by
  intro H K J R I fi ni X z M F M' G d W v x u c E Y D i r t ht l Q k b π
    sound integral bet gr inj iz dim pc hm hl mobile dv pv hx px pu hu pc' zr epi nt la fr so it be sc
  obtain ⟨E',V,e,Y',D',i',r',t',l',Q',k',b',pe,he,ht',_,fr',_,_,_,sc'⟩ := mobile
  obtain ⟨A,flex⟩ := flexible_star G e
  obtain ⟨T,p,g,s,S,j₀,a,pt,hp,_,ds,eq,pj,⟨q,sq⟩,is',da,pa,π',epi'⟩ :=
    A.specialize_epi he pe u pu c pc' dv pv inj hx px π epi
  have zero (i) : (u.comp (p.comp j₀)).ψ (F.a.coord i) = 0 := by
    rw [sq,← Pass.comp_assoc]
    change q.ψ ((u.comp c).ψ (F.a.coord i)) = 0
    rw [zr,map_zero]
  exact test F A he g u p j₀ a W E ht Q k b π' s E' ht' (Q' := Q'.toArithmeticSystem) (k' := k')
    sound integral bet gr dim pc hm hl eq flex pu pt hp pj zero inj iz da pa ds is' epi' nt la fr so it be
    (sc _) fr'.toDefinesRail.toDefinesArithmeticTransport (sc' _)

end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.Upper.lower
