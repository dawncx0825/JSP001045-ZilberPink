import JSP1045.PrymFocusedHodge

/-! Recover rationality at the focus from an honest good pullback.
Choose the full quotient without an extra rank hypothesis. -/
noncomputable section
set_option maxHeartbeats 400000
namespace JSP1045.Prym.LogChange
open Matrix Function Filter _root_.Topology
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems IteratedPeriods MumfordTate.Spec
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart FlagGeneration.CurveDetection
local notation "η" => algebraMap ℚ ℂ
variable {S : Hall} {α : Type} [Fintype α]
    {n : Type} [DecidableEq n] [Fintype n]
    {B : FreeBase (hallChart S) α} {V : Coeff B.star.U.H n}
    {R : Model B.toCurveInduction V} (L : LogChange B V R)
    {j : Hom L.J B.Y.H} {W : Coeff B.star.U.H (Fin 2)}

theorem origin (h : L.Focus j) (x : L.J.Pt) (good : (V.tensor W).plus.Good)
    {N : Matrix (n × Fin 2) (n × Fin 2) ℂ} {C : GL (n × Fin 2) ℂ}
    (nil : IsNilpotent N) (faces : FaceLimit B.toCurveInduction (j.pt x) (R.pair W).P N C) :
    ∃ (m : ℕ) (A : Matrix (Fin m) (n × Fin 2) ℂ)
      (I : Bank.ImageAt B.toCurveInduction (j.pt x) (R.pair W) A),
      Surjective I.β.mulVec ∧ (I.β.map η).mulVecLin.ker = I.N.mulVecLin.range := by
  obtain ⟨y,hy,e⟩ := h.lift x
  obtain ⟨D,fil,p⟩ := L.tensor_frame W (Pass.id _)
  let X := (((V.tensor W).plus.pull L.a).pull (Pass.id _)).basisChange D
  have g : X.Good := Coeff.Good.basisChange (M := D) ((good.pull L.a).pull (Pass.id _)) fil
  have f : FaceLimit B.toCurveInduction (L.d.pt y) (R.pair W).P N C := by
    rw [e];exact faces
  have t := FaceLimit.pull (c := L.C.toCurveInduction) L.d L.a L.eq L.change.time (y := y) f
  have ep : (R.pair W).P ∘ L.a.lift = X.P := by
    funext a
    exact Units.ext ((R.pair_valid W (L.valid a)).trans (p a).symm)
  rw [ep] at t
  have rat := (t.hodge hy nil g).1
  let m := Module.finrank ℂ (Groups.dotPerp N.mulVecLin.range)
  obtain ⟨P,r,s,k⟩ := rat.definedOver_range.exists_msurj_ker (m := Fin m) (Fintype.card_fin m).symm
  obtain ⟨β,rfl⟩ := isRationalPoint_matrix_iff_range.mp r
  have kill : β.map η * N = 0 := (mat_range_le_ker ..).mp k.ge
  exact ⟨m,_,⟨N,C,β,nil,faces,kill,rfl⟩,(Matrix.surjective_mulVec_map_iff β η).mp s,k⟩

end JSP1045.Prym.LogChange
#print axioms JSP1045.Prym.LogChange.origin
