import JSP1045.SliceDenom
import JSP1045.MarkOpen

/-! Realize the localization by a pointed principal chart. -/
noncomputable section
namespace JSP1045.BettiFrame.Family.Generic
open AlgebraicGeometry CategoryTheory Function
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
variable {H : Hall} {s : H.Mark} {σ : FractionRing H.A →+* ℂ}

theorem choose_open [GeometricPeriods.Tin]
    (h : σ.comp (into H.A) = (H.loc s).toRingHom) (i : Stage H.A) :
    ∃ (K : Hall) (e : Pass K H) (τ : Localization.Away i.val →+* K.A),
      e.Inlet i.val ∧ e.lift K.zero = s ∧ τ.comp (loc i) = e.ψ ∧
      (Sp.map τ).pt (K.seat (K.loc K.zero)) = Sp.pt (σ.comp (gen i)) := by
  have hi : H.loc s i.val ≠ 0 := by
    change (H.loc s).toRingHom i.val ≠ 0
    rw [← h, RingHom.comp_apply]
    apply (map_ne_zero_iff σ σ.injective).mpr
    exact (map_ne_zero_iff _ (IsFractionRing.injective H.A (FractionRing H.A))).mpr
      (nonZeroDivisors.ne_zero i.property)
  obtain ⟨K,e,p,l⟩ := Pass.inlet_mark s i.val hi
  let τ := IsLocalization.Away.lift (S := Localization.Away i.val) i.val p.unit
  have tc : τ.comp (loc i) = e.ψ :=
    RingHom.ext fun x => IsLocalization.Away.lift_eq (S := Localization.Away i.val) i.val p.unit x
  refine ⟨K,e,τ,p,l,tc,?_⟩
  change (Sp.map τ).pt (Sp.pt (K.loc K.zero).toRingHom) = _
  rw [Sp.map_pt, Sp.toRingHom_pt]
  apply congrArg Sp.pt
  apply IsLocalization.ringHom_ext (Submonoid.powers i.val)
  change ((K.loc K.zero).toRingHom.comp τ).comp (loc i) = (σ.comp (gen i)).comp (loc i)
  rw [RingHom.comp_assoc, tc, RingHom.comp_assoc, gen_comp, h]
  exact congrArg Sol.toRingHom ((e.loc_lift K.zero).symm.trans (congrArg H.loc l))

end JSP1045.BettiFrame.Family.Generic
#print axioms JSP1045.BettiFrame.Family.Generic.choose_open
