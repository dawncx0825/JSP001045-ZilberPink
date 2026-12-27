import JSP1045.PrymLogCut
import JSP1045.PrymRegularPath

/-! The entire growth condition after clearing the lattice and making
any Cartesian base change. No hypothesis on the speed of approach. -/
noncomputable section
set_option maxHeartbeats 410000
namespace JSP1045.Prym.LogChange
open Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients
open Lattice.Chart Disk.Coordinates Filter _root_.Topology
open scoped Kronecker unitInterval Matrix.Norms.Elementwise
variable {S T : Hall} {α : Type} [Fintype α] {n : Type} [DecidableEq n] [Fintype n]
    {B : FreeBase (hallChart S) α} {V : Coeff B.star.U.H n}
    {R : Model B.toCurveInduction V} (L : LogChange B V R)
    {W : Coeff B.star.U.H (Fin 2)} {f : Pass T L.J} {C : FreeBase (hallChart T) α}
    {d : Hom C.Y.H L.C.Y.H} {a : Pass C.star.U.H L.C.star.U.H}

lemma valid (x : L.C.star.U.H.Mark) : R.Valid (L.a.lift x) := by
  have he : L.a.ψ (B.star.loc.ψ R.L.a) = L.C.star.loc.ψ (L.d.ψ R.L.a) :=
    RingHom.congr_fun (congrArg Hom.ψ L.eq) _
  change B.star.U.H.eval (L.a.lift x) (B.star.loc.ψ R.L.a) ≠ 0
  rw [L.a.eval_lift,RingHom.comp_apply,he]
  exact ((L.unit.map L.C.star.loc.ψ).map _).ne_zero

theorem mild (gv : V.Good) (hw : Along B.toCurveInduction W)
    (ca : L.C.Cartesian f.toHom C d a) (P : C.star.U.H.Mark → GL (n × Fin 2) ℂ)
    (e : ∀ x, (P x).val = tatePeriod⁻¹ •
      (R.period (L.a.lift (a.lift x)) ⊗ₖ (W.P (L.a.lift (a.lift x))).val))
    {p : I → C.star.U.H.Mark} {z : I → ℂ} {y : C.Y.H.Pt}
    (h : Approach C.toCurveInduction p z y) :
    ∃ k : ℕ, (fun i => (P (p i)).val) =O[𝓝[>] 0] (fun i => (1 + ‖z i‖)^k) ∧
      (fun i => (P (p i))⁻¹.val) =O[𝓝[>] 0] (fun i => (1 + ‖z i‖)^k) := by
  have j := h.push (c := L.C.toCurveInduction) d a ca.onOpen ca.time
  have k := j.push (c := B.toCurveInduction) L.d L.a L.eq L.change.time
  have u : L.d.pt (d.pt y) R.L.a ≠ 0 := (L.unit.map (d.pt y).toRingHom).ne_zero
  have r := R.regular gv _ k.cont z k.log k.lim u k.ratio
  apply r.product (C := P ∘ p) (hw k)
  intro i
  simp only [Function.comp_apply,e,R.local_val (L.valid _)]

end JSP1045.Prym.LogChange
#print axioms JSP1045.Prym.LogChange.mild
