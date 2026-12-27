import JSP1045.PrymSaturated
import JSP1045.PrymDivLinear
import JSP1045.PrymClock

/-! Identify the punctured smoothing with the restriction of the
unconstrained linear system by the independent branch parameters. -/
noncomputable section
namespace JSP1045.Prym.FreeBase
open AlgebraicGeometry CategoryTheory Scheme
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {S : AffineChart E} {α : Type} [Fintype α] (B : FreeBase S α)

lemma clock_pull (ht : IsUnit (B.time^2-1)) {C : FreeBase S α}
    (l : PeriodBounds.MarkedSystems.Hom C.Y.H B.Y.H) (ct : C.t = l.ψ B.t) : IsUnit (C.time^2-1) := by
  have h : IsUnit ((l.comp C.star.loc).ψ B.t) := by
    change IsUnit (C.star.loc.ψ (l.ψ B.t))
    rw [← ct]
    exact C.star.inlet.unit
  obtain ⟨j,hj⟩ := B.star.factor _ h
  have e : j.ψ B.time = C.time := by
    unfold time
    refine Eq.trans ?_ (congrArg C.star.loc.ψ ct.symm)
    exact DFunLike.congr_fun (congrArg PeriodBounds.MarkedSystems.Hom.ψ hj) B.t
  simpa only [map_sub,map_pow,map_one,e] using ht.map j.ψ

variable {R : Type} [CommRing R] {X : Scheme.{0}} {π : X ⟶ Sp R}
    {L : X.Line} {s h : X.Raw} (W : BranchSystem L s h π)

theorem linear_identity (C : FreeBase S W.ι) (r : R →+* S.A)
    {U : Scheme.{0}} {q : U ⟶ X} {f : U ⟶ Sp C.star.U.A}
    (e : q ≫ π = f ≫ Sp.map ((C.star.loc.ψ.comp C.x.ψ).comp r)) :
    C.interior s h W.w q f =
      f.linCombo (C.star.loc.ψ ∘ C.branch (r ∘ W.c) (r ∘ W.a)) (fun i => q.rawMap (W.w i)) := by
  let v := fun i => q.rawMap (W.w i)
  let σ := (C.star.loc.ψ.comp C.x.ψ).comp r
  have sq : f.linCombo (σ ∘ W.c) v = q.rawMap s ^ 2 :=
    (Hom.rawMap_linCombo _ _ _ _ _ _ e).symm.trans (by rw [W.sq,map_pow])
  have aux : f.linCombo (σ ∘ W.a) v = q.rawMap h :=
    (Hom.rawMap_linCombo _ _ _ _ _ _ e).symm.trans (by rw [W.aux])
  unfold interior Node.disc
  rw [← sq,← aux]
  simp only [v,σ,Hom.linCombo,Finset.mul_sum,← Finset.sum_sub_distrib,
    Function.comp_apply,RingHom.comp_apply,branch,map_sub,map_mul,map_pow]
  apply Finset.sum_congr rfl
  intro i _
  ring

end JSP1045.Prym.FreeBase
#print axioms JSP1045.Prym.FreeBase.linear_identity
