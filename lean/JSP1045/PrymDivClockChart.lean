import JSP1045.PrymDivClockAll
import JSP1045.PrymModelOpen
import JSP1045.PrymDivCartesian

/-! A chart change preserving time extends a bank over the original
free smoothing base. This includes a change of logarithmic frame
followed by a finite change of the coefficient base. -/
noncomputable section
set_option maxHeartbeats 320000
namespace JSP1045.Prym.Bank
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent
open Lattice.Chart

variable {S T D U : Hall} {E : Edge D.A U.A} {α : Type} [Fintype α]
    {B : FreeBase (hallChart S) α} {C : FreeBase (hallChart T) α}

def along (r : Bank (D := D) (U := U) C.toCurveInduction E)
    {f : Pass T S} {d : Hom C.Y.H B.Y.H} {a : Pass C.star.U.H B.star.U.H}
    (h : B.Radial C f d) (op : B.star.loc.comp a.toHom = d.comp C.star.loc) :
    Bank (D := D) (U := U) B.toCurveInduction E where
  f := a.comp r.f
  g := f.comp r.g
  a := r.a.comp d.ψ
  op := by
    have he : a.ψ.comp B.star.loc.ψ = C.star.loc.ψ.comp d.ψ := congrArg Hom.ψ op
    change (r.f.ψ.comp a.ψ).comp B.star.loc.ψ = _
    rw [RingHom.comp_assoc,he,← RingHom.comp_assoc]
    exact congrArg (fun w : C.Y.A →+* U.A => w.comp d.ψ) r.op
  face := by
    have he : C.x.ψ.comp f.ψ = d.ψ.comp B.x.ψ := congrArg Hom.ψ h.base
    change r.g.ψ.comp f.ψ = (E.base.comp (r.a.comp d.ψ)).comp B.x.ψ
    rw [r.face,RingHom.comp_assoc]
    change (E.base.comp r.a).comp (C.x.ψ.comp f.ψ) = _
    rw [he]
    rfl
  d := r.d
  unit := r.unit
  one := r.one
  coord := by
    change E.t = r.a (d.ψ B.t) * r.d
    rw [h.time]
    exact r.coord

variable {n : Type} [Fintype n] [DecidableEq n] {V : Coeff B.star.U.H n}
    {R : Model B.toCurveInduction V} (L : LogChange B V R)
    {f : Pass T L.J} {d : Hom C.Y.H L.C.Y.H} {a : Pass C.star.U.H L.C.star.U.H}

def rechart (r : Bank (D := D) (U := U) C.toCurveInduction E)
    (h : L.C.Cartesian f.toHom C d a) : Bank (D := D) (U := U) B.toCurveInduction E :=
  let k : L.C.Radial C f d := ⟨Hom.ext h.square.square.comm,h.time,h.free⟩
  (r.along k h.onOpen).along L.change L.eq

lemma face_eq {b : CurveInduction S} (r : Bank (D := D) (U := U) b E) :
    b.x.comp r.origin = r.g.toHom := Hom.ext r.face.symm

end JSP1045.Prym.Bank
#print axioms JSP1045.Prym.Bank.rechart
