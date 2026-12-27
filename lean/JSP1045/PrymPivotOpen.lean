import JSP1045.PrymPivotSplit
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Shrinking
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodSystem
import OAI.NumberTheory.Transcendence.Groups.RSys.RectField

/-! Choose the open before choosing any analytic quotient or its
coordinates. Its basepoint is fixed, so the dimensions match. -/
noncomputable section
set_option maxHeartbeats 290000
namespace JSP1045.Prym.Pivot
open Matrix Function Module
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n]

theorem local_split [GeometricPeriods.Tin] (D : Matrix n n H.A) :
    ∃ (J : Hall) (f : Pass J H), f.Pointed ∧ f.Principal ∧
      ∀ (m : ℕ) (A : J.Mark → Matrix (Fin m) n ℂ), Surjective (A J.zero).mulVec →
      (∀ s, (A s).mulVecLin.ker = (D.map (H.eval (f.lift s))).mulVecLin.range) →
      ∃ (P : Matrix (Fin m) n J.A) (Q : Matrix n (Fin m) J.A),
        P * Q = 1 ∧ ∀ s, A s * Q.map (J.eval s) * P.map (J.eval s) = A s := by
  let E := D.map (H.eval H.zero)
  let r := E.rank
  obtain ⟨i,l,d⟩ := E.exists_submatrix_det_ne_zero (show Fintype.card (Fin r) ≤ E.rank by simp [r])
  have v : H.loc H.zero (D.submatrix i l).det ≠ 0 := by
    change H.eval H.zero _ ≠ 0
    rw [RingHom.map_det];exact d
  obtain ⟨J,f,u,z⟩ := Pass.inlet_mark H.zero _ v
  refine ⟨J,f,z,⟨_,u⟩,fun m A a k => ?_⟩
  have p : IsUnit ((D.map f.ψ).submatrix i l) := by
    apply (isUnit_iff_isUnit_det _).mpr
    have b := u.unit
    rw [RingHom.map_det] at b
    exact b
  have c : Fintype.card (Fin r) + Fintype.card (Fin m) = Fintype.card n := by
    have b := (A J.zero).mulVecLin.finrank_range_add_finrank_ker
    rw [k,z,Module.finrank_pi] at b
    change (A J.zero).rank + E.rank = _ at b
    rw [(surjective_mulVec_iff_rank (A J.zero)).mp a] at b
    rw [Fintype.card_fin r,Nat.add_comm];exact b
  obtain ⟨P,Q,U,h,w⟩ := split (D.map f.ψ) i l p c
  refine ⟨P,Q,h,fun s => ?_⟩
  have kill : A s * D.map (H.eval (f.lift s)) = 0 := (mat_range_le_ker ..).mp (k s).ge
  rw [Matrix.mul_assoc,← Matrix.map_mul,w,Matrix.map_sub _ (map_sub _),Matrix.map_mul,
    Matrix.map_one _ (map_zero _) (map_one _),f.eval_matrix,Matrix.mul_sub,Matrix.mul_one,
    ← Matrix.mul_assoc,kill,Matrix.zero_mul,sub_zero]

end JSP1045.Prym.Pivot
#print axioms JSP1045.Prym.Pivot.local_split
