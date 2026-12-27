import JSP1045.PrymFilLine

/-! A nonzero monodromy operator of degree minus two gives a Tate
line in the tensor of the dual and the original panel. -/
noncomputable section
namespace JSP1045.Prym.TwoStep
open Matrix Function OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Coefficients
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]
variable {n : Type} [Fintype n] [DecidableEq n] {H : Hall}

lemma end_action {X : MHS n} (lo : X.F 0 = ⊤) (hi : X.F 2 = ⊥)
    (M : Matrix n n ℂ) (h : M.mulVecLin.range ≤ X.W 0)
    (k : X.W 1 ≤ M.mulVecLin.ker) (t : HT) :
    (X.action t).val * M = hodgeChar (-1,-1) t • (M * (X.action t).val) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  have e := k (Graph.scalar_mod lo hi t v)
  rw [LinearMap.mem_ker,map_sub,map_smul,sub_eq_zero,mulVecLin_apply,mulVecLin_apply] at e
  rw [Matrix.smul_mulVec,← mulVec_mulVec,← mulVec_mulVec,e,
    bottom_action lo hi (x := M *ᵥ v) (h ⟨v,rfl⟩) t,smul_smul]
  have g : hodgeChar (-1,-1) t * hodgeChar (1,1) t = 1 := by
    rw [← hodgeChar_add,show ((-1,-1) : ℤ × ℤ) + (1,1) = 0 by decide,hodgeChar_zero]
  rw [g,one_smul]

private lemma as_vec {R : Type} [CommRing R] (D M : Matrix n n R) (P : GL n R) (c : R)
    (e : P.val * D = c • (M * P.val)) :
    (glTens (glDual P,P)).val *ᵥ D.vec = c • M.vec := by
  rw [← vec_smul,glTens_dual_vec_iff,Matrix.smul_mul,e]

theorem end_tate (X : Panel 2 H n) (lo : ∀ s, (X.fiber s).F 0 = ⊤)
    (hi : ∀ s, (X.fiber s).F 2 = ⊥) (M : Matrix n n ℚ) (D : Matrix n n H.A) (nz : M ≠ 0)
    (s : H.Mark) (h : (M.map η).mulVecLin.range ≤ (X.fiber s).W 0)
    (k : (X.fiber s).W 1 ≤ (M.map η).mulVecLin.ker)
    (ar : ∀ u v r, (X.tr u v r).val * M.map ρ =
      algebraMap ℤ_[2] ℚ_[2] (H.chi 2 r).val • (M.map ρ * (X.tr u v r).val))
    (cmp : ∀ u, (X.P u).val * D.map (H.eval u) = tatePeriod⁻¹ • (M.map η * (X.P u).val)) :
    ∃ f : (Panel.tate 2 H 1).Map (X.dual.tensor X), f.Mono := by
  have a (u v r) := as_vec _ _ _ _ (ar u v r)
  have d (u) := as_vec _ _ _ _ (cmp u)
  refine (tate_line (X.dual.tensor X) 1 M.vec D.vec
    (mt vec_eq_zero_iff.mp nz) (fun u v r => ?_) (fun u t => ?_) (fun u => ?_)).elim (fun f hf => ⟨f,hf.1⟩)
  · rw [zpow_one]
    exact a u v r
  · rw [Panel.tensor_toRail,HodgeSystem.tensor_fiber,Panel.dual_toRail,HodgeSystem.dual_fiber,
      MHS.tens_action,MHS.dual_action]
    exact as_vec _ _ _ _ (end_action (lo u) (hi u) (M.map η)
      (by rw [X.weight u s];exact h) (by rw [X.weight u s];exact k) t)
  rw [_root_.zpow_neg_one]
  exact d u

end JSP1045.Prym.TwoStep
#print axioms JSP1045.Prym.TwoStep.end_tate
