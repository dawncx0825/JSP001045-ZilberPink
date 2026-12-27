import JSP1045.PrymAntiFrame
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMapsResults

/-! Factor 1 minus the deck involution through the minus panel.
This is defined over the whole smooth base, in both realizations. -/
noncomputable section
set_option maxHeartbeats 175000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Matrix Function Module
open OAI.NumberTheory.Transcendence Cell PeriodBounds GeometricFamilies MarkedSystems Geo

theorem expression_square {n : Type} [Fintype n] [DecidableEq n]
    {A : Type} [AddCommGroup A] [Module ℚ A] (T : A →ₗ[ℚ] A)
    (b : Basis n ℚ A) {M : Matrix n n ℚ} (h : Expresses M (T ∘ b) b)
    (sq : T.comp T = LinearMap.id) (x : n → ℚ) :
    M *ᵥ M *ᵥ x = x := by
  let a := Fintype.linearCombination ℚ b
  have lin (v) : T (a v) = a (M *ᵥ v) := by
    simpa only [a,Fintype.linearCombination_apply,map_sum,map_smul,Function.comp_apply]
      using h.mulVec v
  apply b.formsBasis.bijective_linearCombination.injective
  change a _ = a _
  rw [← lin,← lin]
  exact DFunLike.congr_fun sq _

variable {H : Hall} {n k : Type} [DecidableEq n] [Fintype n] [DecidableEq k] [Fintype k]
    {R : Panel 2 H n} {Q : Panel 2 H k}

theorem project (τ : R.Map R) (a : Q.Map R) (i : a.Mono)
    (h : (Matrix.toLin' a.β).range = (Matrix.toLin' (τ.β + 1)).ker)
    (sq : ∀ x, τ.β *ᵥ τ.β *ᵥ x = x) :
    ∃ p : R.Map Q, a.β * p.β = 1 - τ.β ∧ a.dR * p.dR = 1 - τ.dR := by
  let := Clarity.holds
  let f := Panel.Map.id R + -τ
  have le : f.β.mulVecLin.range ≤ a.β.mulVecLin.range := by
    change f.β.mulVecLin.range ≤ (Matrix.toLin' a.β).range
    rw [h]
    rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker]
    change (τ.β + 1) *ᵥ (1 + -τ.β) *ᵥ x = 0
    rw [← sub_eq_add_neg,sub_mulVec,add_mulVec,one_mulVec,one_mulVec,
      mulVec_sub,sq,sub_add_sub_cancel,sub_self]
  obtain ⟨p,hp⟩ := a.exists_lift i f le
  exact ⟨p,(congrArg (fun u : R.Map R => u.β) hp).trans (sub_eq_add_neg ..).symm,
    (congrArg Panel.Map.dR hp).trans (sub_eq_add_neg ..).symm⟩

theorem deck_projection {Y : SchFT H.A} {j : Y ⟶ Y} (sq : j ≫ j = 𝟙 Y)
    (τ : R.Map R) (a : Q.Map R) (i : a.Mono)
    (h : (Matrix.toLin' a.β).range = (Matrix.toLin' (τ.β + 1)).ker)
    {x : (Sp H.A).pt ℂ} (b : Basis n ℚ ((single Y).HB x ℚ 1))
    (t : Expresses τ.β (pullB x ℚ 1 (singleMap j) ∘ b) b) :
    ∃ p : R.Map Q, a.β * p.β = 1 - τ.β ∧ a.dR * p.dR = 1 - τ.dR := by
  apply project τ a i h
  apply expression_square (pullB x ℚ 1 (singleMap j)) b t
  change (pullS (SFT.anFunctor x) ℚ 1 (singleMap j)).comp
      (pullS (SFT.anFunctor x) ℚ 1 (singleMap j)) = _
  rw [← pullS_comp,← singleMap_comp,sq,singleMap_id,pullS_id]

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.deck_projection
