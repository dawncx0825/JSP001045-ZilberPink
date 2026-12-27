import JSP1045.PrymNodeConstant
import JSP1045.PrymNodeAnchoredAxis

/-! Recover the same evaluation on marked points as in the algebraic
column formula, with no variation of the generic coefficient field. -/
noncomputable section
set_option maxHeartbeats 290000
namespace JSP1045.Prym.FreeBase
open AlgebraicGeometry Filter _root_.Topology Function
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Analytic
open OAI.AlgebraicGeometry.ZilberPink Jacobi Transport AG
open JSP1045.Prym.Graph.Generic
variable {H : Hall} {α : Type} [Finite α]
    {C : FreeBase (hallChart H) α} [Fintype C.ι]
    {x : C.Y.Pt} {A T : Type} [CommRing A] [IsDomain A] [CommRing T]
    {q : ℂ → (Sp T).pt ℂ}
local notation "L" => C.star.loc.ψ

theorem FixedCoords.calibrate (h : C.FixedCoords) (hx : x C.t = 0)
    (v : A →+* H.A) (d : T →+* C.Y.A)
    (inj : Injective (x.toRingHom.comp (C.x.ψ.comp v)))
    (proj : ∀ᶠ t in 𝓝 (0:ℂ),
      q t = Sp.pt ((Disk.axis C.toCurveInduction x t).toRingHom.comp d)) :
    let i := C.star.loc.ψ.comp (C.x.ψ.comp v)
    ∃ (σ : FractionRing A →+* ℂ) (β : ℂ → (Sp (Rx i)).pt ℂ),
      σ.comp (algebraMap A (FractionRing A)) = x.toRingHom.comp (C.x.ψ.comp v) ∧
      ∀ᶠ t in 𝓝[≠] (0:ℂ), HolAt β t ∧
        (Sp.map ((incl i).comp (C.star.loc.ψ.comp d))).pt (β t) = q t ∧
        (Sp.map (Graph.Generic.coeff i)).pt (β t) = Sp.pt σ ∧
        (∀ l, (β t).toRingHom (incl i (L (d l))) = (q t).toRingHom l) ∧
        ∀ m : C.star.U.H.Mark, C.star.loc.pt (C.star.U.H.loc m) = Disk.axis C.toCurveInduction x t →
          ∃ hm : Injective ((C.star.U.H.eval m).comp i),
            (β t).toRingHom = evaluate i (C.star.U.H.eval m) hm := by
  let i := C.star.loc.ψ.comp (C.x.ψ.comp v)
  obtain ⟨f,hf⟩ := h.lifted hx v
  obtain ⟨u,_,_,base,_⟩ := hf.exists
  have hw : Injective ((f u).comp i) := by unfold i; rw [base];exact inj
  have both : ∀ᶠ t in 𝓝[≠] (0:ℂ), (f t).comp i = (f u).comp i ∧
      (f t).comp (C.star.loc.ψ.comp d) = (q t).toRingHom := by
    filter_upwards [hf,proj.filter_mono nhdsWithin_le_nhds] with t ht hp
    refine ⟨ht.2.2.1.trans base.symm,?_⟩
    rw [← RingHom.comp_assoc,ht.2.1,hp,Sp.toRingHom_pt]
  obtain ⟨β,hβ⟩ := anchored_axis i (C.star.loc.ψ.comp d) (f u) hw (hf.mono fun _ e => e.1) both
  refine ⟨(evaluate i (f u) hw).comp (Graph.Generic.coeff i),β,?_,?_⟩
  · apply RingHom.ext
    intro a
    rw [RingHom.comp_apply,RingHom.comp_apply,coeff_incl,evaluate_incl]
    exact DFunLike.congr_fun base a
  filter_upwards [hf,both,hβ] with t ht hb hk
  refine ⟨hk.1,hk.2.1,hk.2.2.1,hk.2.2.2.1,fun m hm => ?_⟩
  have k : Injective ((f t).comp i) := hb.1.symm ▸ hw
  rw [← ht.2.2.2 m hm]
  exact ⟨k,hk.2.2.2.2 k⟩

end JSP1045.Prym.FreeBase
#print axioms JSP1045.Prym.FreeBase.FixedCoords.calibrate
