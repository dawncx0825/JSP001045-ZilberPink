import JSP1045.SliceActual

/-! A curve over the full chart can also be viewed as a curve over
each of its intermediate charts. -/
noncomputable section
namespace JSP1045.HallTile
open AlgebraicGeometry CategoryTheory Function SFT
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
open BettiFrame.Family
variable {H J K L : Hall} {P : SNC H.A} {Q : SNC L.A}
    {y : Option (Fin 1) → (SFT.base (Sp H.A) ⟶ P.U)}
    {z : Option (Fin 1) → (SFT.base (Sp L.A) ⟶ Q.U)}
    {G : AGp (Sp ℂ)} {d : G.SemiData} {x : G.ratPt}

theorem curves_over (pres : PresentsAt d P y H.a x) (inj : Injective H.a.toRingHom)
    (g : Pass L H) (pg : g.Principal) (a : Cart (Sp.map g.ψ) Q.U P.U)
    (hz : ∀ i, (Cart.base _).Comm a (z i) (y i))
    (v : Pass J L) (dv : DenseFinite v) :
    ∃ (K : Hall) (e : Pass K J), e.Principal ∧ Injective K.a.toRingHom ∧ CurveAt Q z (v.comp e) := by
  obtain ⟨K,e,pe,ig,R,T,c,u,b,aff,dim,iu,hu,fib⟩ :=
    actual_curve pres inj (g.comp v) ((DenseFinite.principal pg).comp dv)
  have eq : Sp.map (v.comp e).ψ ≫ Sp.map g.ψ = Sp.map ((g.comp v).comp e).ψ :=
    (Sp.map_comp ..).symm
  obtain ⟨r,hr⟩ := factorSections c a eq hu hz
  exact ⟨K,e,pe,ig,R,T,r,u,b,aff,dim,iu,hr,fib⟩

end JSP1045.HallTile
#print axioms JSP1045.HallTile.curves_over
