import JSP1045.PrymFlexibleBegin
import JSP1045.PrymFlexibleInterior
import JSP1045.PrymStarSmoothing

/-! The whole compact family of the marked-ray comparison can be
specialized to any pass with an injective anchor. The base is the
pullback of the compact curve, with the two given polynomials. -/
noncomputable section
set_option maxHeartbeats 330000
namespace JSP1045.Prym.NodeOrbit.Star
open AlgebraicGeometry CategoryTheory SFT Function
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open MarkedSmoothing HallTile

variable {K V T : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    {e : Pass V F.a.J} (A : Star F e) (he : e.Principal) (g : Pass T A.S)

abbrev ground := (F.Z.baseChange (Sp.map e.ψ)).baseChange (Sp.map (A.p.comp g).ψ)
abbrev groundMarks :=
  liftMarks (F.Z.baseChange (Sp.map e.ψ)) (liftMarks F.Z (unmarked F.Z) (Sp.map e.ψ))
    (Sp.map (A.p.comp g).ψ)

theorem specialize (flex : A.C.Flexible) (inj : Injective T.a.toRingHom) :
    ∃ Z : MarkedSmoothing (K := T) (A.ground g) (A.groundMarks g) N,
      Z.C.Flexible ∧ Z.ComparisonAt A.C (A.o.comp g.toHom)
        (A.smoothing he).cov.curve (A.smoothing he).cov.flip := by
  let m := Repoint.polynomial F.m e
  let W := Repoint.branches (H := V) A.W (Repoint.line F.m e)
    (Repoint.main F.m e) (Repoint.auxiliary F.m e)
  let P : InteriorCover W A.p A.C := Repoint.cover (Repoint.line F.m e)
    (Repoint.main F.m e) (Repoint.auxiliary F.m e) A.cov
  have eq : A.C.x.comp (A.o.comp g.toHom) = g.toHom := by
    rw [← Hom.comp_assoc,A.retract]
    rfl
  have z : (A.o.comp g.toHom).ψ A.C.t = 0 := by
    rw [Hom.comp_ψ,RingHom.comp_apply,A.zero,map_zero]
  exact inner_start m W P g (A.o.comp g.toHom) flex eq z inj A.tm

theorem ground_dim (dim : ∀ x, X.U.π.rdim x = 1) :
    ∀ x, (A.ground g).U.π.rdim x = 1 := by
  let h := (F.Z.baseChange (Sp.map e.ψ)).cart (Sp.map (A.p.comp g).ψ)
  let b := (h.U.comp (F.Z.cart (Sp.map e.ψ)).U).comp F.b.U
  exact fun x => (Scheme.Hom.rdim_baseChange b.pb x).trans (dim _)

theorem ground_connected (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero)))) :
    PathConnectedSpace ((A.ground g).U.pt (T.seat (T.loc T.zero))) := by
  let h := (F.Z.baseChange (Sp.map e.ψ)).cart (Sp.map (A.p.comp g).ψ)
  let b := (h.U.comp (F.Z.cart (Sp.map e.ψ)).U).comp F.b.U
  let p := F.a.proj.comp (e.comp (A.p.comp g))
  have eq : (Sp.map (A.p.comp g).ψ ≫ Sp.map e.ψ) ≫ Sp.map F.a.proj.ψ = Sp.map p.ψ := by
    rw [← Sp.map_comp,← Sp.map_comp]
    rfl
  let c := (b.cast eq).ptHomeo (p.toHom.seat (T.loc T.zero))
  have := HallTile.snc_connected X pc (p.pt (T.loc T.zero))
  exact c.symm.surjective.pathConnectedSpace c.symm.continuous

end JSP1045.Prym.NodeOrbit.Star
#print axioms JSP1045.Prym.NodeOrbit.Star.specialize
