import JSP1045.PrymNodeFixed
import JSP1045.PrymNodeStarAxis
import JSP1045.PrymFilDirect

/-! Lift the exact marked time disk to the punctured chart. The
base value stays constant, even though the perturbed directions need
not stay constant. Identification with a marking is by localization. -/
noncomputable section
set_option maxHeartbeats 250000
namespace JSP1045.Prym.FreeBase
open AlgebraicGeometry Filter _root_.Topology
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Analytic
open OAI.AlgebraicGeometry.ZilberPink Jacobi Transport AG
variable {H : Hall} {α : Type} [Finite α]
    {C : FreeBase (hallChart H) α} [Fintype C.ι]
    {x : C.Y.Pt} {A : Type} [CommRing A]
local notation "U" => C.star.U.A
local notation "L" => C.star.loc.ψ

lemma axis_unique {u v : U →+* ℂ} (e : u.comp L = v.comp L) : u = v := by
  let := C.star.loc.ψ.toAlgebra
  have := C.star.inlet.away
  exact IsLocalization.ringHom_ext (Submonoid.powers C.t) e

theorem FixedCoords.lifted (h : C.FixedCoords) (hx : x C.t = 0) (v : A →+* H.A) :
    ∃ f : ℂ → U →+* ℂ, ∀ᶠ t in 𝓝[≠] (0:ℂ),
      HolAt (fun z => Sp.pt (f z)) t ∧
      (f t).comp L = (Disk.axis C.toCurveInduction x t).toRingHom ∧
      (f t).comp (C.star.loc.ψ.comp (C.x.ψ.comp v)) = x.toRingHom.comp (C.x.ψ.comp v) ∧
      ∀ m : C.star.U.H.Mark,
        C.star.loc.pt (C.star.U.H.loc m) = Disk.axis C.toCurveInduction x t →
          f t = C.star.U.H.eval m := by
  let := C.star.loc.ψ.toAlgebra
  have := C.star.inlet.away
  let a := Disk.axis C.toCurveInduction x
  have hol : HolAt (fun z => Sp.pt (a z).toRingHom) 0 :=
    Sp.regAt_pt_iff.mpr (regAt_pi'.mpr (Sol.regAt_iff.mp (Disk.axis_reg hx)))
  have d : ∀ᶠ t in 𝓝 (0:ℂ), Disk.domain C.toCurveInduction x t :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually
      (Disk.domain_near C.toCurveInduction x)
  have e : ∀ᶠ t in 𝓝 (0:ℂ), (a t).toRingHom C.t = t :=
    d.mono fun _ u => Disk.axis_time C.toCurveInduction u hx
  obtain ⟨f,hf⟩ := Graph.Generic.puncture_axis U C.t e hol
  refine ⟨f,?_⟩
  filter_upwards [hf,(h.axis x).filter_mono nhdsWithin_le_nhds] with t ht he
  have base : (f t).comp L = (a t).toRingHom := ht.2
  refine ⟨ht.1,base,?_,?_⟩
  · rw [← RingHom.comp_assoc,base]
    exact RingHom.ext fun z => DFunLike.congr_fun he (v z)
  · intro m hm
    apply axis_unique (C := C)
    exact base.trans (congrArg (fun z : C.Y.Pt => z.toRingHom) hm.symm)

end JSP1045.Prym.FreeBase
#print axioms JSP1045.Prym.FreeBase.FixedCoords.lifted
