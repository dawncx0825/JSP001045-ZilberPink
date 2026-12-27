import JSP1045.PrymShift
import JSP1045.PrymFace
import JSP1045.PrymLegendreProof
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Tensor
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.TateTwist
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Pullback

/-! Pull the Legendre family back by time. It provides a second
weight-one factor whose independent loops span all two by two matrices. -/
noncomputable section
namespace JSP1045.Prym.FreeBase
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients FlagGeneration.CurveDetection

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {S : AffineChart E} {α : Type} [Finite α] (B : FreeBase S α)

abbrev time := B.star.loc.ψ B.t

theorem legendre_open :
    ∃ (C : FreeBase S α) (l : Hom C.Y.H B.Y.H) (j : Hom C.star.U.H B.star.U.H),
      C.x = B.x.comp l ∧ C.t = l.ψ B.t ∧ C.k = l.ψ ∘ B.k ∧
      B.star.loc.comp j = l.comp C.star.loc ∧ IsUnit (C.time^2 - 1) := by
  obtain ⟨C,l,hl,cx,ct,ck⟩ := B.restrict (B.t^2-1) (by intro j hj; simp [hj])
  have ut : IsUnit C.time := C.star.inlet.unit
  have h : IsUnit ((l.comp C.star.loc).ψ B.t) := by
    change IsUnit (C.star.loc.ψ (l.ψ B.t))
    rw [← ct]
    exact ut
  obtain ⟨j,hj⟩ := B.star.factor _ h
  refine ⟨C,l,j,cx,ct,ck,hj,?_⟩
  simpa only [time,ct,map_sub,map_one,map_pow] using hl.unit.map C.star.loc.ψ

theorem clock (ht : IsUnit (B.time^2-1)) :
    ∃ (p : Pass B.star.U.H (LegendreFamily.line E).H)
      (W : Coeff (LegendreFamily.line E).H (Fin 2)),
      p.ψ ((LegendreFamily.line E).X ()) = B.time ∧ LegendreFamily.Spec W ∧
      ∀ x, MonodromySpan p.pt (W.pull p).toArithmeticSystem x := by
  let H := B.star.U.H
  let f := LegendreFamily.line E
  have d : f.Defined H le_rfl (fun _ => B.time) :=
    (LegendreFamily.defined_iff E H le_rfl _).mpr (B.star.inlet.unit.mul ht)
  obtain ⟨p,hp⟩ := (f.liftHom H le_rfl _ d).exists_pass
  obtain ⟨W,spec⟩ := legendre_complete E
  refine ⟨p,W,?_,spec,(transverse_rich spec.crossed).response p⟩
  change p.toHom.ψ (f.X ()) = _
  rw [hp,Plain.liftHom_X]

variable {n : Type} [DecidableEq n] [Fintype n]

theorem couple (ht : IsUnit (B.time^2-1)) (V : Coeff B.star.U.H n)
    (hv : V.Good) (w : V.w = 1) :
    ∃ (p : Pass B.star.U.H (LegendreFamily.line E).H)
      (W : Coeff (LegendreFamily.line E).H (Fin 2)),
      p.ψ ((LegendreFamily.line E).X ()) = B.time ∧ LegendreFamily.Spec W ∧
      (∀ x, MonodromySpan p.pt (W.pull p).toArithmeticSystem x) ∧
      (V.tensor (W.pull p)).plus.Good ∧ (V.tensor (W.pull p)).plus.w = 0 := by
  obtain ⟨p,W,e,hw,r⟩ := B.clock ht
  refine ⟨p,W,e,hw,r,(hv.tensor (hw.good.pull p)).plus,?_⟩
  rw [Coeff.plus_w,Coeff.tensor_w,Coeff.pull_w,w,hw.weight]
  decide

end JSP1045.Prym.FreeBase
#print axioms JSP1045.Prym.FreeBase.couple
#print axioms JSP1045.Prym.FreeBase.legendre_open
