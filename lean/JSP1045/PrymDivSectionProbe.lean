import JSP1045.PrymDivLogModel
import JSP1045.PrymSimpleAxis

/-! Punctured slices of the actual one-parameter smoothing probe. -/
noncomputable section
set_option maxHeartbeats 230000
namespace JSP1045.Prym.WholeCover
open AlgebraicGeometry CategoryTheory Scheme
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients FlagGeneration.LogLattice
open Analytic Filter _root_.Topology Lattice.Chart

variable {K J : Hall} {X : Scheme.{0}} {π : X ⟶ Sp K.A}
    {L : X.Line} {s h : X.Raw} {W : BranchSystem L s h π}
    {C : FreeBase (hallChart J) W.ι}
    {b : (Sp (MvPolynomial C.ι J.E)).pt ℂ} {y : C.forget.An b}
    (a : SectionAt (W := W) y)

structure Based (y : C.forget.An b) : Prop where
  constants : ∀ r : J.E, y.val.toRingHom (algebraMap J.E C.Y.A r) = algebraMap J.E ℂ r

variable (hy : Based y)

def Based.point (hy : Based y) (x : C.forget.An b) : C.Y.Pt :=
  ⟨x.val.toRingHom,fun r => by
    have eq : (Sp.map C.axes).pt x.val = (Sp.map C.axes).pt y.val := x.prop.trans y.prop.symm
    rw [Sp.map_pt,Sp.map_pt] at eq
    have ev := congrArg Scheme.pt.toRingHom eq
    rw [Sp.toRingHom_pt,Sp.toRingHom_pt] at ev
    have hi := RingHom.congr_fun ev (MvPolynomial.C r)
    rw [RingHom.comp_apply,RingHom.comp_apply,FreeBase.axes,MvPolynomial.eval₂Hom_C] at hi
    exact hi.trans (hy.constants r)⟩

def SectionAt.path (hy : Based y) (z : ℂ) := hy.point (a.j (Coefficients.q z))

theorem SectionAt.probe (hy : Based y) :
    Probe C.toCurveInduction y.val.toRingHom (a.path hy) := by
  refine ⟨a.axis,?_,?_,a.fixed,a.simple⟩
  · refine .of_forall fun z => Sol.isEmbedding.continuousAt_iff.mpr
      (continuousAt_pi.mpr fun r => ?_)
    have c : Continuous (fun x : C.forget.An b => x.val.toRingHom r) := by
      have e : (fun x : C.forget.An b => x.val.toRingHom r) =
          fun x => x.val.eval (Sp.raw r) := funext fun x => (Sp.eval_raw _ _).symm
      rw [e]
      exact continuous_iff_continuousAt.mpr fun x =>
        (show HolAt (fun x : C.forget.An b => x.val.eval (Sp.raw r)) x from
          Scheme.Hom.regAt_eval (Sp.regAt_raw _ _)).continuousAt
    exact (c.comp (a.j.continuous.comp continuous_q)).continuousAt
  intro z
  have eq : Coefficients.q (z+1) = Coefficients.q z := q_step z
  rw [SectionAt.path,SectionAt.path,eq]

theorem generic_probe (C : FreeBase (hallChart J) W.ι) (h : C.PrimeTime) :
    ∃ (b : (Sp (MvPolynomial C.ι J.E)).pt ℂ) (y : C.forget.An b) (a : SectionAt (W := W) y)
      (hy : Based y), (∀ x, y.val.toRingHom x = 0 ↔ C.t ∣ x) ∧
        Probe C.toCurveInduction y.val.toRingHom (a.path hy) := by
  obtain ⟨σ,ker⟩ := h.point
  let x := Sp.pt σ.toRingHom
  let y : C.forget.An (C.forget.pt x) := ⟨x,rfl⟩
  have he : y.val.toRingHom = σ.toRingHom := Sp.toRingHom_pt _
  have hy : Based y := ⟨fun r => by rw [he]; exact σ.commutes r⟩
  have hz : axisTime C y = 0 := by
    rw [axisTime,Sp.eval_raw,he]
    exact (ker _).mpr dvd_rfl
  obtain ⟨a⟩ := section_at (W := W) hz
  exact ⟨_,y,a,hy,fun r => by rw [he];exact ker r,a.probe hy⟩

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.generic_probe
