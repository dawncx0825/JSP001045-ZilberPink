import JSP1045.PrymDivClockFlags
import JSP1045.PrymFocusPanel

/-! The lower-left coefficient of the Legendre residue is one.
Consequently its first column generates every coupled residue
cokernel, regardless of the nilpotence order in the other factor. -/
noncomputable section
set_option maxHeartbeats 360000
namespace JSP1045.Prym
open Matrix Function
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems IteratedPeriods MumfordTate.Spec
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric Transport
open Lattice.Chart FlagGeneration.CurveDetection Disk
open scoped Kronecker

variable {n m : Type} [DecidableEq n] [Fintype n] [Fintype m]

omit [Fintype m] in
theorem TwoStep.clock (g : n → ℤ) (d : Fin 2 → ℤ)
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1) (a : d 0 = 1) (b : d 1 = 0)
    (N : Matrix n n ℂ) (C : Matrix (Fin 2) (Fin 2) ℂ) (e : C 1 0 = 1)
    (U : Matrix m (n × Fin 2) ℂ) (onto : Surjective U.mulVec)
    (kill : (kroneckerSum N C).mulVecLin.range ≤ U.mulVecLin.ker) :
    (standardFiltration (Boundary.Block.twist g d) 0).map U.mulVecLin = ⊤ ∧
    (standardFiltration (Boundary.Block.twist g d) 2).map U.mulVecLin = ⊥ := by
  refine ⟨top_unique ?_,by
    rw [Boundary.Block.twist_two g d (fun i => (hg i).2) a b,Submodule.map_bot]⟩
  intro y _
  obtain ⟨v,rfl⟩ := onto y
  let x (i : n) := v (i,1)
  let t := vecTensor x (Pi.single (0 : Fin 2) (1 : ℂ))
  let u := (kroneckerSum N C).mulVecLin t
  have z : U.mulVecLin u = 0 := kill ⟨t,rfl⟩
  have eq (i : n) : u (i,1) = v (i,1) := by
    dsimp only [u,t]
    rw [mulVecLin_apply,kroneckerSum,Matrix.add_mulVec,kronecker_mulVec_vecTensor,
      kronecker_mulVec_vecTensor,Matrix.one_mulVec,Matrix.one_mulVec,Pi.add_apply,
      vecTensor_apply,vecTensor_apply]
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,e,x]
  refine ⟨v-u,?_,by rw [map_sub,z,sub_zero]; rfl⟩
  rintro ⟨i,j⟩ h
  fin_cases j
  · change g i + d 0 - 1 < 0 at h
    rw [a] at h
    have := (hg i).1
    omega
  · change v (i,1) - u (i,1) = 0
    rw [eq,sub_self]

namespace LogChange
variable [DecidableEq m] [Current] {S T : Hall} {α : Type} [Fintype α]
    {B : FreeBase (hallChart S) α} {V : Coeff B.star.U.H n}
    {R : Model B.toCurveInduction V} (L : LogChange B V R)
    {j : Hom L.J B.Y.H} {W : Coeff B.star.U.H (Fin 2)}
    {M : Matrix (Fin 2) (Fin 2) ℂ} {E : GL (Fin 2) ℂ}
    {f : Pass T L.J} {A : T.Mark → Matrix m (n × Fin 2) ℂ}
    {G : Bank.Rows (b := B.toCurveInduction) (j.comp f.toHom) (R.pair W) A}

theorem row_bounds (F : G.Frame) (h : L.Focus j) (gv : V.Good) (nm : IsNilpotent M)
    (hw : ∀ y : B.Y.Pt, y B.t = 0 → FaceLimit B.toCurveInduction y W.P M E)
    (rel : M * E.val = E.val * Cusp.N)
    (g : ∀ i, 0 ≤ V.grade i ∧ V.grade i ≤ 1) (a : W.grade 0 = 1) (b : W.grade 1 = 0)
    (s : T.Mark) : (F.fiber s).F 0 = ⊤ ∧ (F.fiber s).F 2 = ⊥ := by
  have k := L.rows_kernel G h gv nm hw rel s
  rw [f.eval_lift] at k
  change _ = (h.residue.map (f.pt (T.loc s)).toRingHom).mulVecLin.range at k
  rw [h.specialize] at k
  rw [F.flag,F.flag]
  have e : Cusp.residue 0 1 0 = 1 := by
    rw [← clockR_map]
    simp [clockR]
  exact TwoStep.clock V.grade W.grade g a b _ _ e _ (G.surj s) k.ge

end LogChange
end JSP1045.Prym
#print axioms JSP1045.Prym.LogChange.row_bounds
