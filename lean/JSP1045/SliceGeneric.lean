import JSP1045.SliceLefschetz
import JSP1045.MarkedConjugate
import JSP1045.MarkOpen

/-! A curve over any field of definition equipped with an embedding
inducing the anchor. The anchor need not be an algebraic point. -/
noncomputable section
namespace JSP1045.BettiFrame.Family
open AlgebraicGeometry CategoryTheory Function SFT
open OAI.NumberTheory.Transcendence Groups Cell PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
attribute [local instance] expTheory AGp.GeometryTheory.assemblyStep

variable {H : Hall} {P : SNC H.A} {y : Option (Fin 1) → (base (Sp H.A) ⟶ P.U)}
    {G : AGp (Sp ℂ)} {d : G.SemiData} {x : G.ratPt} {w : H.Pt}
    {K : Type} [Field K] [CharZero K]

set_option maxHeartbeats 660000 in
theorem slice_generic (pres : PresentsAt d P y w x)
    (φ : H.A →+* K) (σ : K →+* ℂ) (e : σ.comp φ = w.toRingHom) :
    ∃ (Q : SNC K) (z : Option (Fin 1) → (base (Sp K) ⟶ Q.U))
      (a : Cart (Sp.map φ) Q.U P.U) (U : SchFT K)
      (u : Option (Fin 1) → (base (Sp K) ⟶ U)) (f : U ⟶ Q.U),
      (∀ i, (Cart.base _).Comm a (z i) (y i)) ∧
      Smooth U.π ∧ (∀ t, U.π.rdim t = 1) ∧ PathConnectedSpace (U.pt (Sp.pt σ)) ∧
      IsAffine U.X ∧ Injective u ∧ (∀ i, u i ≫ f = z i) ∧
      Injective (pullB (Sp.pt σ) ℚ 1 (singleMap f)) := by
  let Q := P.baseChange (Sp.map φ)
  let a := (P.cart (Sp.map φ)).U
  let z i := (Cart.base (Sp.map φ)).liftMap a (y i)
  have comm (i) : (Cart.base _).Comm a (z i) (y i) := Cart.comm_liftMap ..
  obtain ⟨b,hb⟩ := pres
  have eq : Sp.map σ ≫ Sp.map φ = Sp.map w.toRingHom := by rw [← Sp.map_comp, e]
  obtain ⟨c,-⟩ := factorSections b a eq hb comm
  have pe : (Sp.map σ).pt q = Sp.pt σ := by simp [q]
  let h := c.ptHomeo pe
  have : PathConnectedSpace (G.alg.pt q) := d.good.pathConnected q
  have : PathConnectedSpace (Q.U.pt (Sp.pt σ)) := h.surjective.pathConnectedSpace h.continuous
  have : IsQuasiProjective Q.U.π := by
    have := IsProjective.isQuasiProjective Q.bar.π
    have := IsQuasiProjective.of_isImmersion Q.j.hom
    rw [← Q.j.over]
    infer_instance
  obtain ⟨U,u,f,s⟩ := SliceField.curveSlice SliceField.lefschetz σ Q.U z
  exact ⟨Q,z,a,U,u,f,comm,s⟩

end JSP1045.BettiFrame.Family
#print axioms JSP1045.BettiFrame.Family.slice_generic
