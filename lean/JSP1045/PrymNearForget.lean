import JSP1045.PrymNearBasis

/-! The compact normalization kernel is independent of the selected mark. -/
noncomputable section
set_option maxHeartbeats 230000
namespace JSP1045.Prym.FaceFrame
open AlgebraicGeometry CategoryTheory Matrix Module
open OAI.NumberTheory.Transcendence Cell PeriodBounds GeometricFamilies MarkedSystems

variable {V : Hall} {n : Type} [Fintype n] [DecidableEq n] {X D : SchFT V.A} {u : D ⟶ X}
    (l : Marking V n (pair u) 1) (P : ArithmeticSystem 2 V n)
    (fr : l.DefinesArithmeticTransport P)
    (a : (pair u).Stiff (SFT.anOver _) V.seat)
    (b : (single X).Stiff (SFT.anOver _) V.seat)

include fr a b in
theorem forget_uniform (s t : V.Mark) (v : n → ℚ) :
    forgetB (V.seat (V.loc s)) ℚ 1 u ((l.b s).equivFun.symm v) = 0 ↔
    forgetB (V.seat (V.loc t)) ℚ 1 u ((l.b t).equivFun.symm v) = 0 := by
  let q := PathConnectedSpace.somePath s t
  let p := (Path.Homotopic.Quotient.mk q).map V.loc
  have tr : a.tr ℚ 1 p ((l.b s).equivFun.symm v) = (l.b t).equivFun.symm v := by
    have h : a.tr ℚ 1 p ((l.b s).equivFun.symm v) =
        (l.b t).equivFun.symm ((P.betti s t p).val *ᵥ v) := by
      rw [Basis.equivFun_symm_apply,Basis.equivFun_symm_apply,map_sum]
      simp_rw [map_smul]
      exact (frame_path a fr s t (q.map V.loc.continuous)).mulVec v
    rw [show P.betti s t p = 1 from P.betti_loc s t _,Units.val_one,one_mulVec] at h
    exact h
  have m : forgetB (V.seat (V.loc t)) ℚ 1 u (a.tr ℚ 1 p ((l.b s).equivFun.symm v)) =
      b.tr ℚ 1 p (forgetB (V.seat (V.loc s)) ℚ 1 u ((l.b s).equivFun.symm v)) :=
    b.pullS_tr ℚ 1 a p (inCone (singleMap u)) _
  rw [tr] at m
  rw [m,map_eq_zero_iff _ (b.tr ℚ 1 p).injective]

end JSP1045.Prym.FaceFrame
#print axioms JSP1045.Prym.FaceFrame.forget_uniform
