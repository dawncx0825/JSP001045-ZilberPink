import JSP1045.PrymArithmeticCut
import JSP1045.PrymFaceProduct
import JSP1045.PrymModelLimit
import JSP1045.PrymClockLimit

/-! A fixed center, rational nilpotent operator, and limiting GL matrix
for all rays after a logarithmic frame change and any Cartesian pullback. -/
noncomputable section
set_option maxHeartbeats 410000
namespace JSP1045.Prym.LogChange
open Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems IteratedPeriods
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Transport
open Lattice.Chart Disk
open scoped Kronecker
variable {S T : Hall} {α : Type} [Fintype α] {n : Type} [DecidableEq n] [Fintype n]
    {B : FreeBase (hallChart S) α} {V : Coeff B.star.U.H n}
    {R : Model B.toCurveInduction V} (L : LogChange B V R)
    {W : Coeff B.star.U.H (Fin 2)} {f : Pass T L.J} {C : FreeBase (hallChart T) α}
    {d : Hom C.Y.H L.C.Y.H} {a : Pass C.star.U.H L.C.star.U.H}

theorem tensor_limit (gv : V.Good) {M : Matrix (Fin 2) (Fin 2) ℂ} {E : GL (Fin 2) ℂ}
    (hw : ∀ y : B.Y.Pt, y B.t = 0 → FaceLimit B.toCurveInduction y W.P M E)
    (ca : L.C.Cartesian f.toHom C d a) (P : C.star.U.H.Mark → GL (n × Fin 2) ℂ)
    (e : ∀ x, (P x).val = tatePeriod⁻¹ •
      (R.period (L.a.lift (a.lift x)) ⊗ₖ (W.P (L.a.lift (a.lift x))).val))
    (y : C.Y.Pt) (hy : y C.t = 0) :
    ∃ (U : GL n ℚ) (A : GL n ℂ), IsNilpotent (nilLog U) ∧
      θ • (A.val * R.residue (L.d.pt (d.pt y))) = logTurn U * A.val ∧
      FaceLimit C.toCurveInduction y P (kroneckerSum (logTurn U) M)
        (tatePeriodUnit⁻¹ • glTens (A,E)) := by
  have t : L.d.pt (d.pt y) B.t = 0 := by
    change y (d.ψ (L.d.ψ B.t)) = 0
    rw [L.change.time,ca.time,hy]
  have u : L.d.pt (d.pt y) R.L.a ≠ 0 := (L.unit.map (d.pt y).toRingHom).ne_zero
  obtain ⟨U,A,nil,res,h⟩ := R.face gv t u
  have j := FaceLimit.pull (c := L.C.toCurveInduction) L.d L.a L.eq L.change.time
    (y := d.pt y) h
  have k := FaceLimit.pull (c := L.C.toCurveInduction) L.d L.a L.eq L.change.time
    (y := d.pt y) (hw _ t)
  have l := FaceLimit.pull (c := C.toCurveInduction) d a ca.onOpen ca.time (y := y) j
  have m := FaceLimit.pull (c := C.toCurveInduction) d a ca.onOpen ca.time (y := y) k
  refine ⟨U,A,nil,res,l.tensor m P ?_⟩
  intro x
  simp only [Function.comp_apply,e,R.local_val (L.valid _)]

end JSP1045.Prym.LogChange
#print axioms JSP1045.Prym.LogChange.tensor_limit
