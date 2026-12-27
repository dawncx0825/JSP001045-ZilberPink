import JSP1045.PrymFocusPanel

/-! The full quotient is reached simultaneously in a genuinely good
frame on the centered chart, without any goodness assumption on the
unrestricted local coefficient. -/
noncomputable section
set_option maxHeartbeats 490000
namespace JSP1045.Prym.LogChange
open Matrix Function Filter _root_.Topology
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems IteratedPeriods MumfordTate.Spec
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric Transport
open Lattice.Chart FlagGeneration.CurveDetection Disk
variable [Current] [GeometricPeriods.Tin] {S : Hall} {α : Type} [Fintype α]
    {n : Type} [DecidableEq n] [Fintype n]
    {B : FreeBase (hallChart S) α} {V : Coeff B.star.U.H n}
    {R : Model B.toCurveInduction V} (L : LogChange B V R)
    {j : Hom L.J B.Y.H} {W : Coeff B.star.U.H (Fin 2)}
    {T : Hall} {m : Type} [DecidableEq m] [Fintype m]
    {f : Pass T L.J} {A : T.Mark → Matrix m (n × Fin 2) ℂ}

theorem good_center (h : L.Focus j) (good : (V.tensor W).plus.Good)
    (G : Bank.Rows (b := B.toCurveInduction) (j.comp f.toHom) (R.pair W) A) :
    ∃ (o : Hom T L.C.Y.H) (X : Coeff L.C.star.U.H (n × Fin 2)),
      o.ψ L.C.t = 0 ∧ X.Good ∧
      Nonempty (∀ s, Bank.ImageAt L.C.toCurveInduction (o.pt (T.loc s)) X (A s)) := by
  obtain ⟨i,e,z,-⟩ := L.C.reach 1 one_ne_zero
  have w := h.2.2 i z
  rw [e] at w
  have eq : L.d.comp i = j := w
  obtain ⟨D,fil,p⟩ := L.tensor_frame W (Pass.id _)
  let X := (((V.tensor W).plus.pull L.a).pull (Pass.id _)).basisChange D
  have g : X.Good := Coeff.Good.basisChange (M := D) ((good.pull L.a).pull (Pass.id _)) fil
  have ep : (R.pair W).P ∘ L.a.lift = X.P := by
    funext a
    exact Units.ext ((R.pair_valid W (L.valid a)).trans (p a).symm)
  refine ⟨i.comp f.toHom,X,?_,g,⟨fun s => ?_⟩⟩
  · change f.ψ (i.ψ L.C.t) = 0
    rw [z,map_zero]
  let I := G.img s
  let y := i.pt (f.pt (T.loc s))
  have ev : L.d.pt y = j.pt (f.pt (T.loc s)) :=
    congrArg (fun v : Hom L.J B.Y.H => v.pt (f.pt (T.loc s))) eq
  have k : FaceLimit B.toCurveInduction (L.d.pt y) (R.pair W).P I.N I.C := by
    rw [ev]; exact I.faces
  have t := FaceLimit.pull (c := L.C.toCurveInduction) L.d L.a L.eq L.change.time (y := y) k
  rw [ep] at t
  exact ⟨I.N,I.C,I.β,I.nil,t,I.kill,I.comparison⟩

end JSP1045.Prym.LogChange
#print axioms JSP1045.Prym.LogChange.good_center
