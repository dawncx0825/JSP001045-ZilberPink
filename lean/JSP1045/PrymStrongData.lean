import JSP1045.PrymFlexibleResult

/-! Keep the morphism of the full affine charts, its punctured
restriction and the exact collapsed section through every change of
denominator. The two ambient curves need not have the same markings. -/
noncomputable section
set_option maxHeartbeats 205000
namespace JSP1045.Prym.MarkedSmoothing
open AlgebraicGeometry CategoryTheory Function SFT
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi


variable {K H S J : Hall} {α β : Type} [Finite α] [Finite β]
    (A : FreeBase (hallChart S) β) (X : SchFT A.star.U.A) (σ : X ⟶ X)
    (B : FreeBase (hallChart H) α) (o : Hom K B.Y.H) (P : SchFT B.star.U.A) (τ : P ⟶ P)

def StrongTrace : Prop :=
  ∃ (w : Pass S K) (d : Hom A.Y.H B.Y.H) (v : Pass A.star.U.H B.star.U.H)
    (a : Cart (Sp.map v.ψ) X P), w.Principal ∧ w.Pointed ∧
    a.Comm a σ τ ∧ d.ψ B.t = A.t ∧ B.star.loc.comp v.toHom = d.comp A.star.loc ∧
    B.x.comp d = (B.x.comp o).comp (w.toHom.comp A.x) ∧
    ∀ {L : Hall} (p : Hom L A.Y.H), p.ψ A.t = 0 →
      d.comp p = (o.comp w.toHom).comp (A.x.comp p)


variable {A X σ B o P τ} {C : FreeBase (hallChart J) β}
    {Y : SchFT C.star.U.A} {δ : Y ⟶ Y} {u : Pass J S} {d : Hom C.Y.H A.Y.H}
    {p : Pass C.star.U.H A.star.U.H}

theorem StrongTrace.move (h : StrongTrace A X σ B o P τ) (op : u.Principal) (pu : u.Pointed)
    (rad : A.Radial C u d) (face : A.star.loc.comp p.toHom = d.comp C.star.loc)
    {j : SFT.Cart (Sp.map p.ψ) Y X} (hj : j.Comm j δ σ) :
    StrongTrace C Y δ B o P τ := by
  obtain ⟨w,b,v,j₀,wp,wt,je,bt,com,anchor,close⟩ := h
  obtain ⟨k,eq⟩ := cart_compared (v := v) (p := p) j j₀ hj je
  refine ⟨w.comp u,b.comp d,v.comp p,k,wp.comp op,wt.comp pu,eq,?_,?_,?_,?_⟩
  · change d.ψ (b.ψ B.t) = C.t
    rw [bt,rad.time]
  · change B.star.loc.comp (v.toHom.comp p.toHom) = (b.comp d).comp C.star.loc
    rw [← Hom.comp_assoc,com,Hom.comp_assoc,face,Hom.comp_assoc]
  · change B.x.comp (b.comp d) = (B.x.comp o).comp ((w.toHom.comp u.toHom).comp C.x)
    rw [← Hom.comp_assoc,anchor]
    simp only [Hom.comp_assoc,← rad.base]
  · intro L y hb
    change (b.comp d).comp y = (o.comp (w.toHom.comp u.toHom)).comp (C.x.comp y)
    rw [Hom.comp_assoc,close (d.comp y) (by rw [Hom.comp_ψ,RingHom.comp_apply,rad.time];exact hb),
      ← Hom.comp_assoc A.x,← rad.base]
    simp only [Hom.comp_assoc]

end JSP1045.Prym.MarkedSmoothing
#print axioms JSP1045.Prym.MarkedSmoothing.StrongTrace.move
