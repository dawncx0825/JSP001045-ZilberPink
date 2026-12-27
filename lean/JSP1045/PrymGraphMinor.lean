import JSP1045.PrymPivotOpen
import JSP1045.PrymGraphSquare

/-! Choose a principal open on which a fixed matrix of regular
functions has full column rank. The marked base point stays fixed. -/
noncomputable section
set_option maxHeartbeats 260000
namespace JSP1045.Prym.Graph
open Matrix Function OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
variable {T U : Hall} {m k : Type} [Fintype m] [Fintype k] [DecidableEq k]

theorem minor [GeometricPeriods.Tin] (D : Matrix m k T.A)
    (h : Injective (D.map (T.eval T.zero)).mulVec) :
    ∃ (U : Hall) (f : Pass U T), f.Pointed ∧ f.Principal ∧
      ∀ s, Injective (D.map (T.eval (f.lift s))).mulVec := by
  obtain ⟨i,hI⟩ := minj_exists_rows_unit h
  have v : T.loc T.zero (D.submatrix i id).det ≠ 0 := by
    change T.eval T.zero _ ≠ 0
    rw [RingHom.map_det]
    exact ((isUnit_iff_isUnit_det _).mp hI).ne_zero
  obtain ⟨U,f,u,z⟩ := Pass.inlet_mark T.zero _ v
  refine ⟨U,f,z,⟨_,u⟩,fun s => ?_⟩
  have a : IsUnit ((D.map (T.eval (f.lift s))).submatrix i id) := by
    apply (isUnit_iff_isUnit_det _).mpr
    have b := u.unit.map (U.eval s)
    rw [f.eval_lift]
    rw [← RingHom.comp_apply,RingHom.map_det] at b
    exact b
  intro x y e
  apply mulVec_injective_of_isUnit a
  exact funext fun j => congrFun e (i j)

lemma lift_inj {f : Pass U T} (hf : f.Principal) {s : U.Mark} (i : Injective (U.eval s)) :
    Injective (T.eval (f.lift s)) := by
  rw [f.eval_lift]
  exact i.comp hf.injective

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.minor
