import JSP1045.PrymActualSlice
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Post

/-! Étale parameter coordinates on the full point spaces, before slicing
the one-dimensional time fibers. -/
noncomputable section
namespace JSP1045.Prym.Near
open AlgebraicGeometry CategoryTheory Scheme Filter Topology
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Analytic
open OAI.AlgebraicGeometry.ZilberPink Jacobi

variable {J : Hall} {α : Type} [Finite α] (C : FreeBase (hallChart J) α)

def axial (b : (Sp (MvPolynomial C.ι J.E)).pt ℂ) (i : C.ι) : ℂ :=
  b.eval (Sp.raw (MvPolynomial.X i))

lemma axis_chart (b : (Sp (MvPolynomial C.ι J.E)).pt ℂ) :
    HolIsoAt (axial C) b := by
  have : NumberField J.E := {}
  have : DiscreteTopology ((Sp J.E).pt ℂ) := Cell.discrete_sp_nf
  let e := (Sp.map (MvPolynomial.C : J.E →+* MvPolynomial C.ι J.E)).pt (A := ℂ)
  have iso : HolIsoAt (fun z => (e z,axial C z)) b :=
    (Sp.chart_mvPolynomial _).holIsoAt_pt (x := b)
      (fun i => Sp.raw (MvPolynomial.X i)) (fun _ => Sp.regAt_raw _ _)
  have d : HolIsoAt (fun x : (Sp J.E).pt ℂ × (C.ι → ℂ) => x.2) (e b,axial C b) := by
    refine ⟨regAt_snd,fun u => (e b,u),regAt_const.prodMk regAt_id,?_,.rfl⟩
    have o : {e b} ∈ 𝓝 (e b) := (isOpen_discrete _).mem_nhds rfl
    filter_upwards [continuousAt_fst.preimage_mem_nhds o] with y hy
    exact Prod.ext (show y.1 = e b from hy).symm rfl
  exact d.comp (f := fun z => (e z,axial C z)) (x := b) iso

def time (x : (Sp C.Y.A).pt ℂ) := x.eval (Sp.raw C.t)

theorem axis_time (x : (Sp C.Y.A).pt ℂ) :
    HolIsoAt (fun z => (C.forget.pt z,time C z)) x := by
  have iso := (C.time_chart x.support).holIsoAt_pt (x := x) (fun _ : Unit => Sp.raw C.t)
    (fun _ => Sp.regAt_raw _ _)
  have u : HolIsoAt (fun f : Unit → ℂ => f ()) (fun _ => time C x) := by
    refine ⟨regAt_apply _,fun v _ => v,RegAt.pi fun _ => regAt_id,.of_forall ?_,.rfl⟩
    exact fun _ => funext fun ⟨⟩ => rfl
  exact ((HolIsoAt.id (x := C.forget.pt x)).prodMap u).comp
    (f := fun z => (C.forget.pt z,fun _ : Unit => time C z)) (x := x) iso

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.axis_chart
#print axioms JSP1045.Prym.Near.axis_time
