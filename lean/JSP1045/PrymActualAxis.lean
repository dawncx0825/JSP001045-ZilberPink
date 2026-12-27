import JSP1045.PrymActualSlice
import JSP1045.PrymActualNodal
import JSP1045.PrymDivPivot
import JSP1045.PrymPrimeTime

/-! The exact time axis used by the proper topological probe defines
regular germs in the exponential parameter, at a generic complex point. -/
noncomputable section
set_option maxHeartbeats 430000
namespace JSP1045.Prym.WholeCover
open AlgebraicGeometry CategoryTheory Scheme
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients FlagGeneration.LogLattice
open Analytic Filter _root_.Topology

variable {K J : Hall} {X : Scheme.{0}} {π : X ⟶ Sp K.A}
    {L : X.Line} {s h : X.Raw} {W : BranchSystem L s h π}
    {C : FreeBase (hallChart J) W.ι}
    {b : (Sp (MvPolynomial C.ι J.E)).pt ℂ} {y : C.forget.An b}
    (a : SectionAt (W := W) y)

lemma SectionAt.hol : HolAt a.j 0 := by
  obtain ⟨g,hg,le,_⟩ := (axis_local y).exists_symm
  have hz : axisTime C y = 0 := by rw [← a.center];exact a.right.self_of_nhds
  rw [hz] at hg
  have hj : Tendsto a.j (𝓝 0) (𝓝 y) := by
    simpa only [a.center] using (a.j.continuous.tendsto 0)
  apply hg.holAt.congr
  filter_upwards [hj.eventually le,a.right] with z h h'
  change g (axisTime C (a.j z)) = a.j z at h
  rwa [h'] at h

def SectionAt.eval (z : ℂ) := (a.j (Coefficients.q z)).val.toRingHom

theorem SectionAt.axis : Lattice.Axis C.t y.val.toRingHom a.eval := by
  have hz : axisTime C y = 0 := by rw [← a.center];exact a.right.self_of_nhds
  refine ⟨(Sp.eval_raw y.val _).symm.trans hz,?_,?_⟩
  · filter_upwards [qzero.eventually a.right] with z h
    exact (Sp.eval_raw (a.j (Coefficients.q z)).val C.t).symm.trans h
  intro r
  have h : HolAt (fun x : C.forget.An b => x.val.toRingHom r) (a.j 0) :=
    (show HolAt (fun x : C.forget.An b => x.val.eval (Sp.raw r)) (a.j 0) from
      Scheme.Hom.regAt_eval (Sp.regAt_raw _ _)).congr
        (.of_forall fun x => Sp.eval_raw _ _)
  refine ⟨fun z => (a.j z).val.toRingHom r,(h.comp a.hol).analyticAt,?_,.rfl⟩
  exact congrArg (fun x : C.forget.An b => x.val.toRingHom r) a.center

theorem generic_axis (C : FreeBase (hallChart J) W.ι) (h : C.PrimeTime) :
    ∃ (b : (Sp (MvPolynomial C.ι J.E)).pt ℂ) (y : C.forget.An b) (a : SectionAt (W := W) y),
      (∀ x, y.val.toRingHom x = 0 ↔ C.t ∣ x) ∧ Lattice.Axis C.t y.val.toRingHom a.eval := by
  obtain ⟨σ,ker⟩ := h.point
  let x := Sp.pt σ.toRingHom
  let y : C.forget.An (C.forget.pt x) := ⟨x,rfl⟩
  have he : y.val.toRingHom = σ.toRingHom := Sp.toRingHom_pt _
  have hz : axisTime C y = 0 := by
    rw [axisTime,Sp.eval_raw,he]
    exact (ker _).mpr dvd_rfl
  obtain ⟨a⟩ := section_at (W := W) hz
  exact ⟨_,y,a,fun r => by rw [he];exact ker r,a.axis⟩

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.generic_axis
