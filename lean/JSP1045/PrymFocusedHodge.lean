import JSP1045.PrymCenteredCut
import JSP1045.PrymFaceHodge

/-! The local coefficients before restriction are only equivariant.
Pull their periods to a centered good coefficient before applying
the nilpotent orbit theorem. -/
noncomputable section
set_option maxHeartbeats 400000
namespace JSP1045.Prym.LogChange
open Matrix Function Filter _root_.Topology
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems IteratedPeriods MumfordTate.Spec
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart FlagGeneration.CurveDetection
local notation "η" => algebraMap ℚ ℂ
variable {S : Hall} {α : Type} [Fintype α]
    {n m : Type} [DecidableEq n] [Fintype n] [Fintype m] [DecidableEq m]
    {B : FreeBase (hallChart S) α} {V : Coeff B.star.U.H n}
    {R : Model B.toCurveInduction V} (L : LogChange B V R)
    {j : Hom L.J B.Y.H} {W : Coeff B.star.U.H (Fin 2)}

lemma Focus.lift {L : LogChange B V R} {j : Hom L.J B.Y.H}
    (h : L.Focus j) (x : L.J.Pt) : ∃ y : L.C.Y.Pt, y L.C.t = 0 ∧ L.d.pt y = j.pt x := by
  obtain ⟨i,e,z,-⟩ := L.C.reach 1 one_ne_zero
  have w := h.2.2 i z
  rw [e] at w
  refine ⟨i.pt x,?_,?_⟩
  · change x (i.ψ L.C.t) = 0
    rw [z,map_zero]
  exact congrArg (fun f : Hom L.J B.Y.H => f.pt x) w

theorem pair_hodge (h : L.Focus j) (x : L.J.Pt)
    (good : (V.tensor W).plus.Good) (wt : (V.tensor W).plus.w = 0)
    {A : Matrix m (n × Fin 2) ℂ}
    (I : Bank.ImageAt B.toCurveInduction (j.pt x) (R.pair W) A)
    (onto : Surjective I.β.mulVec) (ker : (I.β.map η).mulVecLin.ker = I.N.mulVecLin.range) :
    ∃ Y : MHS m, Y.F = (fun p => (standardFiltration (R.pair W).grade p).map A.mulVecLin) ∧
      Y.W = fun p => (mw I.N p).map (I.β.map η).mulVecLin := by
  obtain ⟨y,hy,e⟩ := h.lift x
  obtain ⟨D,fil,p⟩ := L.tensor_frame W (Pass.id _)
  let X := (((V.tensor W).plus.pull L.a).pull (Pass.id _)).basisChange D
  have g : X.Good := Coeff.Good.basisChange (M := D) ((good.pull L.a).pull (Pass.id _)) fil
  have f : FaceLimit B.toCurveInduction (L.d.pt y) (R.pair W).P I.N I.C := by
    rw [e];exact I.faces
  have t := FaceLimit.pull (c := L.C.toCurveInduction) L.d L.a L.eq L.change.time (y := y) f
  have ep : (R.pair W).P ∘ L.a.lift = X.P := by
    funext a
    exact Units.ext ((R.pair_valid W (L.valid a)).trans (p a).symm)
  rw [ep] at t
  let G : Bank.ImageAt L.C.toCurveInduction y X A :=
    ⟨I.N,I.C,I.β,I.nil,t,I.kill,I.comparison⟩
  exact G.hodge hy g wt onto ker

end JSP1045.Prym.LogChange
#print axioms JSP1045.Prym.LogChange.pair_hodge
