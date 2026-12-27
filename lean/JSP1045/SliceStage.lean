import JSP1045.SliceDenom
import JSP1045.SliceTransfer
import JSP1045.SliceLefschetz

/-! Choose the Lefschetz curve and spread it to a principal open
while retaining a witness to the two analytic fiber tests. -/
noncomputable section
namespace JSP1045.BettiFrame.Family.Generic
open AlgebraicGeometry CategoryTheory Function SFT
open OAI.NumberTheory.Transcendence Cell
variable {R : Type} [CommRing R] [IsDomain R] [CharZero R] {Y : SchFT R} {J : Type} [Finite J]

set_option maxHeartbeats 820000 in
theorem stage (y : J → (base (Sp R) ⟶ Y)) (fp : IsFP Y.π)
    (σ : FractionRing R →+* ℂ)
    [Smooth (Y.baseChange (Sp.map (into R))).π]
    [IsQuasiProjective (Y.baseChange (Sp.map (into R))).π]
    [PathConnectedSpace ((Y.baseChange (Sp.map (into R))).pt (Sp.pt σ))] :
    ∃ (i : Stage R) (P : SNC (Localization.Away i.val))
      (g : P.U ⟶ Y.baseChange (Sp.map (loc i)))
      (z : J → (base (Sp (Localization.Away i.val)) ⟶ P.U)),
      IsAffineHom P.U.π ∧ (∀ t, P.U.π.rdim t = 1) ∧
      Injective z ∧ (∀ j, z j ≫ g = (Cart.base (Sp.map (loc i))).liftMap (Y.cart _) (y j)) ∧
      SliceFiber (Sp.pt (σ.comp (gen i))) g := by
  let := inputResolution
  let k := Sp.map (into R)
  let d j := (Cart.base k).liftMap (Y.cart k) (y j)
  obtain ⟨U,x,f,sm,dim,pc,aff,inj,eq,mono⟩ :=
    SliceField.curveSlice SliceField.lefschetz σ (Y.baseChange k) d
  obtain ⟨i,P,g,z,a,r,aff',dim',comm,hz,hy,-⟩ := denominator y fp U dim f x eq
  have e : (Sp.map (gen i)).pt (Sp.pt σ) = Sp.pt (σ.comp (gen i)) := by simp
  refine ⟨i,P,g,z,aff',dim',?_,hy,(fiber_change e comm).mp ⟨pc,mono⟩⟩
  intro j l h
  apply inj
  rw [← (hz j).liftMap_eq, ← (hz l).liftMap_eq, h]

end JSP1045.BettiFrame.Family.Generic
#print axioms JSP1045.BettiFrame.Family.Generic.stage
