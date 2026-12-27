import JSP1045.PrymUniformAxis
import JSP1045.PrymFixedCoords

/-! A time displacement fixes the entire base point when the chosen
spatial coordinates include an étale coordinate system on the base. -/
noncomputable section
set_option maxHeartbeats 190000
namespace JSP1045.Prym.FreeBase
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Analytic
open OAI.AlgebraicGeometry.ZilberPink Jacobi Transport AG
open Filter _root_.Topology
variable {H : Hall} {α : Type} [Finite α]
    {C : FreeBase (hallChart H) α} [Fintype C.ι]

theorem FixedCoords.axis (h : C.FixedCoords) (x : C.Y.Pt) :
    ∀ᶠ t in 𝓝 (0:ℂ), C.x.pt (Disk.axis C.toCurveInduction x t) = C.x.pt x := by
  obtain ⟨κ,fin,y,et,coord⟩ := h
  obtain ⟨f,_,left,_⟩ := (et.iso (C.x.pt x)).exists_inverse
  have hx : Tendsto (fun t : ℂ => (x,t)) (𝓝 0) (𝓝 (x,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hd := hx.eventually (Disk.domain_near C.toCurveInduction x)
  have hu : Tendsto (Disk.axis C.toCurveInduction x) (𝓝 0) (𝓝 x) := by
    have b := (Disk.axis_cont C.toCurveInduction
      (x := x) (z := 0) hd.self_of_nhds).tendsto.comp hx
    change Tendsto (Disk.axis C.toCurveInduction x) (𝓝 0) (𝓝 (Disk.axis C.toCurveInduction x 0)) at b
    rw [Disk.axis_zero] at b
    exact b
  have v := (C.x.pt.continuous.tendsto x).comp hu
  filter_upwards [hd,v.eventually left] with t dt lt
  have e : C.x.pt (Disk.axis C.toCurveInduction x t) ∘ y = C.x.pt x ∘ y := by
    funext i
    obtain ⟨j,hj⟩ := coord i
    change Disk.axis C.toCurveInduction x t (C.x.ψ (y i)) = x (C.x.ψ (y i))
    rw [hj]
    exact congrFun (Disk.axis_base C.toCurveInduction dt) j
  exact lt.symm.trans ((congrArg f e).trans left.self_of_nhds)

theorem FixedCoords.axis_comp (h : C.FixedCoords) (x : C.Y.Pt)
    {J : Hall} (v : Hom H J) :
    ∀ᶠ t in 𝓝 (0:ℂ), (Disk.axis C.toCurveInduction x t).toRingHom.comp
      (C.x.ψ.comp v.ψ) = x.toRingHom.comp (C.x.ψ.comp v.ψ) := by
  filter_upwards [h.axis x] with t ht
  exact RingHom.ext fun a => DFunLike.congr_fun ht (v.ψ a)

end JSP1045.Prym.FreeBase
#print axioms JSP1045.Prym.FreeBase.FixedCoords.axis
#print axioms JSP1045.Prym.FreeBase.FixedCoords.axis_comp
