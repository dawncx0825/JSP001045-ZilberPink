import JSP1045.PrymScalarTransport
import JSP1045.LevelCover
import OAI.AlgebraicGeometry.ZilberPink.Period.TransitionBound

/-! On a simultaneous level-four cover, an ambiguity of sign
in the arithmetic transport vanishes. The cover preserves a prescribed
marking and surjects on the entire marking space. -/
noncomputable section
namespace JSP1045.Prym
open Matrix OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
  OAI.AlgebraicGeometry.ZilberPink.Period
open scoped Matrix.Norms.Elementwise

variable {n : Type} [DecidableEq n] [Fintype n] {H : Hall}

private theorem rigid_four {A B : Matrix n n ℚ_[2]}
    (a : ‖A - 1‖ ≤ 1 / 4) (b : ‖B - 1‖ ≤ 1 / 4)
    (h : A = B ∨ A = -B) : A = B := by
  rcases h with e|e
  · exact e
  ext i j
  have h₁ := (Matrix.norm_le_iff (by norm_num : (0 : ℝ) ≤ 1/4)).mp a i i
  have h₂ := (Matrix.norm_le_iff (by norm_num : (0 : ℝ) ≤ 1/4)).mp b i i
  have l := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h₁ h₂)
  rw [e,Matrix.sub_apply,Matrix.neg_apply,Matrix.sub_apply,Matrix.one_apply_eq,
    show -B i i - 1 + (B i i - 1) = -(2 : ℚ_[2]) by ring,norm_neg] at l
  have v : ‖(2 : ℚ_[2])‖ = 1 / 2 := by simpa [one_div] using (Padic.norm_p (p := 2))
  linarith

set_option maxHeartbeats 360000 in
lemma sign_cover (X Y : ArithmeticSystem 2 H n)
    (e : ∀ r : H.Anchor, (X.onAnchor r).val = (Y.onAnchor r).val ∨
      (X.onAnchor r).val = -(Y.onAnchor r).val) :
    ∃ (J : Hall) (f : Pass J H), f.ψ.Etale ∧ f.ψ.Finite ∧ f.lift J.zero = H.zero ∧
      Function.Surjective f.lift ∧ ∀ s t r, (X.pull f).tr s t r = (Y.pull f).tr s t r := by
  obtain ⟨K,f,ef,ff,af,sf,hf⟩ := level_cover X H.zero
  obtain ⟨J,g,eg,fg,ag,sg,hg⟩ := level_cover (Y.pull f) K.zero
  refine ⟨J,f.comp g,PeriodBounds.ReturnBounds.etale_comp ef eg,fg.comp ff,?_,sf.comp sg,?_⟩
  · exact (congrArg f.lift ag).trans af
  have hx : LevelFour (X.pull (f.comp g)) := by
    rw [X.pull_comp]
    exact hf.pull g
  have hy : LevelFour (Y.pull (f.comp g)) := by
    rw [Y.pull_comp]
    exact hg
  intro s t r
  have u := e (H.moor _ _ ((f.comp g).sendLift s t r))
  simp only [ArithmeticSystem.onAnchor_moor] at u
  apply Units.ext
  apply rigid_four (hx s t r) (hy s t r)
  simp only [ArithmeticSystem.pull_tr]
  exact u

end JSP1045.Prym
#print axioms JSP1045.Prym.sign_cover
