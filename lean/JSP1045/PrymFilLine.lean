/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Jacobi/PeriodGeneration/TateLine.lean
Changes for JSP1045. Use the rational column directly, retaining the arithmetic action over
the 2-adics, and extend the construction to the bottom weight of a two-step filtration.
-/
import JSP1045.PrymFilRank
import JSP1045.PrymComparisonFrame
import OAI.NumberTheory.Transcendence.Groups.RSys.Invariants
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SystemMaps

/-! A rational column representing a Tate line in a period panel.
The construction uses a rational vector with its arithmetic and Hodge actions. -/
noncomputable section
namespace JSP1045.Prym.TwoStep
open Matrix Function OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Coefficients
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]
variable {n : Type} [Fintype n] [DecidableEq n] {H : Hall}

lemma bottom_action {X : MHS n} (lo : X.F 0 = ⊤) (hi : X.F 2 = ⊥)
    {x : n → ℂ} (hx : x ∈ X.W 0) (t : HT) : (X.action t).val *ᵥ x = x := by
  have h : X.W 0 ≤ LinearMap.ker ((X.action t).val - 1).mulVecLin := by
    rw [X.W_eq]
    refine iSup₂_le fun i he => ?_
    change i.1 + i.2 ≤ 0 at he
    by_cases z : X.piece i = ⊥
    · rw [z]; exact bot_le
    have fst := X.opposed.piece_fst_mem lo hi z
    have hlo : conjSub (X.F 0) = ⊤ := by rw [lo,OrderIso.map_top]
    have hhi : conjSub (X.F 2) = ⊥ := by rw [hi,OrderIso.map_bot]
    have snd := X.opposed.swap.piece_fst_mem hlo hhi
      (mt (X.opposed.swap_piece_eq_bot i.1 i.2).mp z)
    change 0 ≤ i.1 ∧ i.1 < 2 at fst
    change 0 ≤ i.2 ∧ i.2 < 2 at snd
    have e : i = 0 := Prod.ext (by change i.1 = 0;omega) (by change i.2 = 0;omega)
    intro y hy
    rw [LinearMap.mem_ker,mulVecLin_apply,sub_mulVec,one_mulVec,
      X.action_mulVec t hy,e,hodgeChar_zero,one_smul,sub_self]
  have eq := h hx
  rwa [LinearMap.mem_ker,mulVecLin_apply,sub_mulVec,one_mulVec,sub_eq_zero] at eq

private lemma column {R : Type} [CommRing R] (A : Matrix n n R)
    (x y : n → R) (c : R) (h : A *ᵥ x = c • y) :
    A * replicateCol Unit x = replicateCol Unit y * (c • (1 : Matrix Unit Unit R)) := by
  rw [Matrix.mul_smul,Matrix.mul_one,← replicateCol_mulVec,h,replicateCol_smul]

theorem tate_line (X : Panel 2 H n) (i : ℤ) (v : n → ℚ) (d : n → H.A) (nz : v ≠ 0)
    (ar : ∀ s t r, (X.tr s t r).val *ᵥ (ρ ∘ v) =
      (algebraMap ℤ_[2] ℚ_[2] (H.chi 2 r ^ i).val) • (ρ ∘ v))
    (act : ∀ s t, ((X.fiber s).action t).val *ᵥ (η ∘ v) = hodgeChar (-i,-i) t • (η ∘ v))
    (cmp : ∀ s, (X.P s).val *ᵥ (H.eval s ∘ d) = tatePeriod^(-i) • (η ∘ v)) :
    ∃ f : (Panel.tate 2 H i).Map X, f.Mono ∧ f.β = replicateCol Unit v := by
  refine ⟨⟨⟨replicateCol Unit v,?_,?_⟩,replicateCol Unit d,?_⟩,?_,rfl⟩
  · intro s t r
    rw [Panel.tate,Panel.powers_toRail,HodgeSystem.powers_toRod,ArithmeticSystem.powers_tr,
      scalarPadic_val]
    exact column _ _ _ _ (ar s t r)
  · intro s
    refine isHom_of_intertwine _ (fun t => ?_)
    rw [Panel.tate,Panel.powers_toRail,HodgeSystem.powers_fiber,MHS.step_action]
    exact (column _ _ _ _ (act s t)).symm
  · intro s
    change (X.P s).val * replicateCol Unit (H.eval s ∘ d) =
      replicateCol Unit (η ∘ v) * ((Panel.tate 2 H i).P s).val
    rw [Panel.tate,Panel.powers_P,scalar_val,Units.val_zpow_eq_zpow_val]
    exact column _ _ _ _ (cmp s)
  · change Injective (replicateCol Unit v).mulVec
    rw [mulVec_injective_iff,linearIndependent_unique_iff]
    exact nz

theorem has_unit (X : Panel 2 H n)
    (lo : ∀ s, (X.fiber s).F 0 = ⊤) (hi : ∀ s, (X.fiber s).F 2 = ⊥)
    (v : n → ℚ) (d : n → H.A) (nz : v ≠ 0)
    (ar : ∀ s t r, (X.tr s t r).val *ᵥ (ρ ∘ v) = ρ ∘ v)
    (wt : η ∘ v ∈ (X.fiber H.zero).W 0)
    (cmp : ∀ s, (X.P s).val *ᵥ (H.eval s ∘ d) = η ∘ v) :
    HasUnit (m := FI.of n) X := by
  refine (tate_line X 0 v d nz ?_ ?_ ?_).elim (fun f h => ⟨f,h.1⟩)
  · intro s t r
    rw [zpow_zero,Units.val_one,map_one,one_smul,ar]
  · intro s t
    rw [neg_zero,show ((0,0) : ℤ × ℤ) = 0 from rfl,hodgeChar_zero,one_smul]
    exact bottom_action (lo s) (hi s) (by rw [X.weight s H.zero]; exact wt) t
  intro s
  rw [neg_zero,zpow_zero,one_smul,cmp]

end JSP1045.Prym.TwoStep
#print axioms JSP1045.Prym.TwoStep.tate_line
#print axioms JSP1045.Prym.TwoStep.has_unit
